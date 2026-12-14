# Research Progression Chronicle (Rounds 0–12)

This document chronicles the systematic reduction, de-singularization, and geometric
improvement of verified counterexamples to Dürer's conjecture (strictly convex
triangulated polyhedra whose every edge unfolding overlaps) starting from Barish's
2026 shallow-cap construction.

All numeric metrics below are computed directly from the exact rational coordinates
in `examples/` by [`verify/verify_all.py`](../verify/verify_all.py) and archived in
[`catalog.json`](../catalog.json).

---

## Mathematical Setting & Verification Modes

Every open cap in this repository is a triangulated topological disk $C = (P, Z, F)$
with $n_{\text{rim}}$ boundary vertices (usually $3$, $6$, or $27$) and $V - n_{\text{rim}}$
interior vertices, strictly concave in $Z$ (every face plane lies strictly above all
non-incident vertices), inducing exact positive Gaussian curvatures
$\kappa_z = \tfrac{1}{2}\sum \det(g_R, g_L) > 0$.

For a shallow cap $C(s) = (P, sZ, F)$ ($s \to 0^+$), every valid edge unfolding
induces a rim-rooted spanning cut forest $T$ on the interior vertices. Exact
first-order overlap witnesses fall into two classes:

1. **Edge-score witnesses (`edgeScore < 0`):** For an interior cut edge $(x \to y)$
   with subtree $S_x$, the exact first-order overlap functional
   $$W(x \to y; S_x) = \sum_{z \in S_x \setminus \{x\}} \kappa_z \, (P_y - P_x) \cdot (P_x - P_z) < 0$$
   forces local self-overlap at $x$ for all sufficiently small $s > 0$.
2. **Vertex-fan witnesses (`hub_spec` / interior vertex-fan):** At an interior vertex
   $v$, two non-adjacent incident faces $(f_1, f_2)$ partition the spokes into two
   arcs; if the cumulative first-order rotational displacement entering $v$ from the
   arc opposite $v$'s parent lies strictly inside the exact Minkowski difference cone
   $K_{f_1} - K_{f_2}$, then faces $f_1$ and $f_2$ overlap for all sufficiently small $s > 0$.

Our standalone verifier [`verify/verify_all.py`](../verify/verify_all.py) checks:
- **Mode A**: `edgeScore` + an explicit minimal `hub_spec` (empty `hub_spec` = **pure `edgeScore` UNSAT**, requiring zero vertex-fan witnesses!).
- **Mode B**: `edgeScore` + all interior vertex-fan witnesses.
- **Mode C**: `edgeScore` + all interior and rim vertex-fan witnesses.

Assembling four 3-rim caps onto a shallow tetrahedron (top cap $C_+$ plus three
bottom sub-caps $T_1, T_2, T_3$ around a bottom apex $r_{\text{bot}}$) yields a
closed strictly convex triangulated 3D polyhedron with
$$V = 4 V_{\text{cap}} - 8, \qquad F = 8 V_{\text{cap}} - 20$$
vertices and faces. Asymmetric 2-cap "lens" assemblies ($C_+$ glued to a 2-piece-immune
bottom cap $C_-$ containing only two full sub-caps $K_1, K_2$ plus a compact blocker
$T_3$) break the $4V_{\text{cap}} - 8$ scaling down to $\approx 3 V_{\text{cap}} + 3$.

---

## Round 0: Barish Baseline (2026)

| File | Type | $V$ | $F$ | $\min d_{\text{int}}$ | Stacked? | $\theta_{\max}$ | $\log_{10}(d_{\min}/D)$ | $P / Z$ denom bits |
| :--- | :--- | ---: | ---: | ---: | :---: | ---: | ---: | ---: |
| [`r0_barish_71v_3rim.json`](../examples/history/r0_barish_71v_3rim.json) | 3-rim convex cap | 71 | 137 | 3 | Yes | $180.0000^\circ$ | $-34.82$ | 169 / 297 |

- **Construction:** Purely stacked 3-rim cap with 71 vertices (137 faces), 16 degree-3
  pocket tips, and extreme dyadic nesting ($d_{\min}/D \approx 1.52 \times 10^{-35}$,
  $\kappa_{\max}/\kappa_{\min} \approx 7.18 \times 10^{88}$).
- **Closed 3D assembly:** Gluing 4 copies on a tetrahedron produces a **276-vertex /
  548-face** closed strictly convex polyhedron ($4 \times 71 - 8 = 276$).
- **Key limitations:** Huge coordinate spread ($10^{-35}$), nearly flat slivers
  ($\theta_{\max} \approx 180^\circ$, $\text{alt}_{\min}/D \approx 10^{-50}$),
  and 276 vertices in 3D.

---

## Round 1: Pruning, Non-Stacked Caps, and Abstract Lower Benchmarks

| File | Type | $V$ | $F$ | $\min d_{\text{int}}$ | Stacked? | $\theta_{\max}$ | $\log_{10}(d_{\min}/D)$ | $P / Z$ denom bits |
| :--- | :--- | ---: | ---: | ---: | :---: | ---: | ---: | ---: |
| [`r1_cap_63v_4rim_clean.json`](../examples/history/r1_cap_63v_4rim_clean.json) | 4-rim convex cap | 63 | 120 | 3 | No | $180.0000^\circ$ | $-15.09$ | 105 / 158 |
| [`r1_cap_71v_3rim_nonstacked.json`](../examples/history/r1_cap_71v_3rim_nonstacked.json) | 3-rim convex cap | 71 | 137 | 3 | No | $180.0000^\circ$ | $-11.08$ | 289 / 136 |
| [`r1_abstract_22v_3rim.json`](../examples/history/r1_abstract_22v_3rim.json) | 3-rim abstract cap | 22 | 39 | 3 | Yes | $179.9997^\circ$ | $-4.81$ | 34 / — |

**Key advances in Round 1:**
1. **Pruning & clean coordinate scale:** Eliminated 8 redundant vertices by moving to
   a 4-rim quadrilateral boundary (`r1_cap_63v_4rim_clean.json`), simultaneously cutting
   the coordinate spread by nearly 20 orders of magnitude ($\log_{10}(d_{\min}/D)$ from
   $-34.82$ to $-15.09$).
2. **First non-stacked strictly convex 3-rim cap:** Demonstrated via
   `r1_cap_71v_3rim_nonstacked.json` that purely stacked combinatorics is *not*
   required for an ununfoldable 3-rim convex cap.
3. **22-vertex abstract benchmark:** Dropping the global concave height-lift constraint
   (assigning independent positive curvatures $\kappa_z > 0$ directly) yielded a
   22-vertex / 39-face abstract 3-rim cap (`r1_abstract_22v_3rim.json`) proved UNSAT
   by exact Z3 with a single hub-fan witness.

---

## Round 2: First Sub-71 3-Rim Caps, First Sub-200 Closed Polyhedron, First Drawable Caps, and 140° Abstract Cap

| File | Type | $V$ | $F$ | $\min d_{\text{int}}$ | Stacked? | $\theta_{\max}$ | $\log_{10}(d_{\min}/D)$ | $P / Z$ denom bits |
| :--- | :--- | ---: | ---: | ---: | :---: | ---: | ---: | ---: |
| [`r2_cap_68v_3rim_stacked.json`](../examples/history/r2_cap_68v_3rim_stacked.json) | 3-rim convex cap | 68 | 131 | 3 | Yes | $180.0000^\circ$ | $-8.16$ | 59 / 96 |
| [`r2_cap_67v_6rim_drawable.json`](../examples/history/r2_cap_67v_6rim_drawable.json) | 6-rim convex cap | 67 | 126 | 3 | No | $179.6507^\circ$ | $-2.99$ | 20 / 757 |
| [`r2_polyhedron_196v_388f.json`](../examples/history/r2_polyhedron_196v_388f.json) | Closed 3D polyhedron | 196 | 388 | 3 | — | $179.9796^\circ$ | $-3.89$ / $-4.47$ | 49 / 104 |
| [`r2_abstract_22v_4rim_drawable.json`](../examples/history/r2_abstract_22v_4rim_drawable.json) | 4-rim abstract cap | 22 | 38 | 4 | No | $178.6536^\circ$ | $-2.57$ | 10 / — |
| [`abstract_cap_63v_9rim_140deg.json`](../examples/champions/abstract_cap_63v_9rim_140deg.json) | 9-rim abstract cap | 63 | 115 | 4 | No | $140.2505^\circ$ | $-8.96$ | 20 / — |

**Key advances in Round 2:**
1. **Breaking Barish's 71-vertex 3-rim barrier:** Tightened the stacked 3-rim hub
   mechanism to 68 vertices (`r2_cap_68v_3rim_stacked.json`), verified in Modes A/B/C
   with only 59-bit $P$ and 96-bit $Z$ denominators.
2. **Breaking 200 vertices in 3D via forced-cycle caps:** Introduced the **forced 3-cycle**
   architecture ($v_1 \to v_2 \to v_3 \to v_1$, blocked from exiting by compact
   force-child gadgets). Using a 51-vertex 3-rim cap in a tetrahedral assembly gave a
   **196-vertex / 388-face** closed strictly convex 3D polyhedron
   (`r2_polyhedron_196v_388f.json`), cutting 80 vertices off Barish's 276v polyhedron.
3. **First true-scale printable convex cap:** Replacing nested dyadic pockets with
   wide **S8 gadgets** on a 6-rim boundary broke $d_{\min}/D > 10^{-3}$
   (`r2_cap_67v_6rim_drawable.json`, $\log_{10}(d_{\min}/D) = -2.99$).
4. **Angle barrier for abstract caps:** `abstract_cap_63v_9rim_140deg.json` achieved
   $\theta_{\max} = 140.25^\circ$ with **zero degree-3 interior vertices** ($\min d_{\text{int}} = 4$),
   establishing the target benchmark for low-obtuseness strictly convex caps.

---

## Round 3: 50v 3-Rim Cap, 156v Lens Polyhedron, and First Zero-Deg-3 Convex Angle Breakthrough (167.12°)

| File | Type | $V$ | $F$ | $\min d_{\text{int}}$ | Stacked? | $\theta_{\max}$ | $\log_{10}(d_{\min}/D)$ | $P / Z$ denom bits |
| :--- | :--- | ---: | ---: | ---: | :---: | ---: | ---: | ---: |
| [`r3_cap_50v_3rim_stacked_cycle.json`](../examples/history/r3_cap_50v_3rim_stacked_cycle.json) | 3-rim convex cap | 50 | 95 | 3 | No | $179.9698^\circ$ | $-4.01$ | 41 / 181 |
| [`r3_polyhedron_192v_380f.json`](../examples/history/r3_polyhedron_192v_380f.json) | Closed 3D polyhedron | 192 | 380 | 3 | — | $179.9973^\circ$ | $-4.08$ / $-5.71$ | 49 / 204 |
| [`r3_polyhedron_156v_308f_lens.json`](../examples/history/r3_polyhedron_156v_308f_lens.json) | Closed 3D polyhedron | 156 | 308 | 3 | — | $179.9968^\circ$ | $-5.85$ / $-5.58$ | 81 / 187 |
| [`r3_cap_57v_3rim_167deg_zerodeg3.json`](../examples/history/r3_cap_57v_3rim_167deg_zerodeg3.json) | 3-rim convex cap | 57 | 109 | 4 | No | $167.1232^\circ$ | $-4.30$ | 17 / 229 |
| [`r3_polyhedron_220v_436f_167deg_zerodeg3.json`](../examples/history/r3_polyhedron_220v_436f_167deg_zerodeg3.json) | Closed 3D polyhedron | 220 | 436 | 4 | — | $167.1338^\circ$ | $-4.85$ / $-5.49$ | 17 / 183 |

**Key advances in Round 3:**
1. **50-vertex forced-cycle 3-rim cap:** Eliminating one redundant vertex from the
   51-vertex cycle cap yielded `r3_cap_50v_3rim_stacked_cycle.json` (pure `edgeScore`
   Mode-A UNSAT!) and the 192-vertex tetrahedral polyhedron (`r3_polyhedron_192v_380f.json`).
2. **2-Cap Lens Architecture (156v in 3D):** Replaced the three 51v bottom sub-caps
   of the tetrahedral assembly with a single **2-piece-immune** 108v bottom cap $C_-$,
   glued directly to a 51v top cap $C_+$. Because any cut tree on the closed polyhedron
   induces either a 1-piece rim-rooted forest on $C_+$ or $C_-$, or a 2-piece rim-edge
   split on $C_-$ (all proved globally UNSAT via exact Fraction Z3), the total closed
   polyhedron dropped to **156 vertices / 308 faces** (`r3_polyhedron_156v_308f_lens.json`).
3. **Non-stacked NS8 gadget — zero degree-3 vertices & 167.12° strictly convex cap:**
   Replaced degree-3 pocket tips with an 8-vertex **non-stacked force-child gadget (NS8)**
   having $\min d_{\text{int}} = 4$. Placing 6 NS8 gadgets around a 3-cycle gave the first
   strictly convex cap with $\theta_{\max} < 170^\circ$ (`r3_cap_57v_3rim_167deg_zerodeg3.json`,
   $\theta_{\max} = 167.12^\circ$) and the first **zero-degree-3 closed 3D strictly convex
   counterexample** (`r3_polyhedron_220v_436f_167deg_zerodeg3.json`, $V = 220$, $F = 436$,
   $\min \deg = 4$, $\theta_{\max} = 167.13^\circ$, 94,612 exact 3D half-spaces $< 0$,
   superseded in Round 7 by `r7_polyhedron_484v_964f_regtet_158deg.json`, in Round 8 by `r8_polyhedron_868v_1732f_regtet_snsf34_154deg.json`, and in Round 9 by `polyhedron_2116v_4228f_regtet_snsfq86_k16d6_151deg.json`).

---

## Round 4: 28v Single Bent-Arm Hub Cap, 104v Tet Polyhedron, 165.45° NS8 Limit, and Zero-Zoom Drawability

| File | Type | $V$ | $F$ | $\min d_{\text{int}}$ | Stacked? | $\theta_{\max}$ | $\log_{10}(d_{\min}/D)$ | $P / Z$ denom bits |
| :--- | :--- | ---: | ---: | ---: | :---: | ---: | ---: | ---: |
| [`cap_28v_3rim_stacked.json`](../examples/champions/cap_28v_3rim_stacked.json) | 3-rim convex cap | 28 | 51 | 3 | Yes | $179.9942^\circ$ | $-32.65$ | 145 / 381 |
| [`r4_polyhedron_104v_204f_tet.json`](../examples/history/r4_polyhedron_104v_204f_tet.json) | Closed 3D polyhedron | 104 | 204 | 3 | — | $179.9989^\circ$ | $-37.47$ / $-47.49$ | 193 / 487 |
| [`r4_polyhedron_153v_302f_lens.json`](../examples/history/r4_polyhedron_153v_302f_lens.json) | Closed 3D polyhedron | 153 | 302 | 3 | — | $179.9993^\circ$ | $-5.70$ / $-6.14$ | 81 / 267 |
| [`r4_cap_57v_3rim_165deg_zerodeg3.json`](../examples/history/r4_cap_57v_3rim_165deg_zerodeg3.json) | 3-rim convex cap | 57 | 109 | 4 | No | $165.4506^\circ$ | $-8.09$ | 27 / 27 |
| [`r4_cap_57v_6rim_drawable_zerozoom.json`](../examples/history/r4_cap_57v_6rim_drawable_zerozoom.json) | 6-rim convex cap | 57 | 106 | 3 | No | $176.1629^\circ$ | $-1.80$ | 10 / 34 |
| [`r4_cap_57v_3rim_drawable_regular_tet.json`](../examples/history/r4_cap_57v_3rim_drawable_regular_tet.json) | 3-rim convex cap | 57 | 109 | 3 | No | $176.1777^\circ$ | $-2.10$ | 9 / 30 |

**Key advances in Round 4:**
1. **Vertex-Count Revolution — 28v 3-Rim Cap & 104v Closed 3D Polyhedron:**
   - Replacing the 3-cycle architecture with a **single bent-arm hub mechanism**
     (`r`, bent-arm pivot `l`, helper `w_H2`, 7v core pocket `H`, splitter `s_l`, and
     14v macro double-gadget `GlA`+`GlB`) slashed the strictly convex 3-rim cap from
     50v all the way down to **28 vertices / 51 faces**
     ([`cap_28v_3rim_stacked.json`](../examples/champions/cap_28v_3rim_stacked.json)) —
     purely stacked, verified UNSAT in Modes A, B, and C with a **single** hub-fan
     witness at `r`!
   - Assembling 4 copies on a shallow tetrahedron reached **104 vertices / 204 faces**
     ([`r4_polyhedron_104v_204f_tet.json`](../examples/history/r4_polyhedron_104v_204f_tet.json)) —
     superseded in Round 5 by the 87v lens assembly.
2. **Lens Polyhedron Stepping Stone — 153v / 302f:**
   - Tightening the 2-cap lens assembly with a 50v top cap and 106v 2-piece-immune
     bottom cap reached **153 vertices / 302 faces**
     ([`r4_polyhedron_153v_302f_lens.json`](../examples/history/r4_polyhedron_153v_302f_lens.json)).
3. **NS8 Single-Collector Angle Limit — 165.45° (Zero Degree-3):**
   - Tightening the NS8 force-child geometry pushed the maximum triangle angle to
     **165.4506°** ([`r4_cap_57v_3rim_165deg_zerodeg3.json`](../examples/history/r4_cap_57v_3rim_165deg_zerodeg3.json)),
     within $0.45^\circ$ of NS8's hard $165.000^\circ$ geometric floor (broken in Round 5
     by multi-wall gadgets).
4. **Zero-Zoom Drawability & 3-Digit Integer Grid Champions (spread/$\theta_{\min}$ pushed further in Round 7!):**
   - **6-rim zero-zoom stepping stone** ([`r4_cap_57v_6rim_drawable_zerozoom.json`](../examples/history/r4_cap_57v_6rim_drawable_zerozoom.json)):
     $d_{\min}/D = 0.01569 = 1/63.7$ ($\log_{10} = -1.80$, **+33.0 orders of magnitude**
     above Barish!), $\text{alt}_{\min}/D = 1.50 \times 10^{-3}$, $\theta \in [0.93^\circ, 176.16^\circ]$,
     10-bit $P$ / 34-bit $Z$ — superseded in Round 7 by `cap_57v_6rim_s8_ultra_spread.json` ($1/60.49$).
   - **3-rim regular-triangle drawable stepping stone** ([`r4_cap_57v_3rim_drawable_regular_tet.json`](../examples/history/r4_cap_57v_3rim_drawable_regular_tet.json)):
     $d_{\min}/D = 1/124.5$, $\theta \in [1.61^\circ, 176.18^\circ]$, 9-bit $P$ / 30-bit $Z$ — superseded in Round 7 by `cap_57v_3rim_s8_equil_spread.json` ($1/101.12$).
   - **3-digit pure-integer 2D grids (still unbeaten!):** [`cap_57v_3rim_drawable_3digit_int.json`](../examples/champions/cap_57v_3rim_drawable_3digit_int.json)
     ($[-500, 500]^2$) and [`cap_57v_6rim_drawable_3digit_int.json`](../examples/champions/cap_57v_6rim_drawable_3digit_int.json)
     ($[-950, 950]^2$), both with exact integer 2D coordinates ($P$ denom = 1) and 27-bit $Z$.
   - **Drawable zero-deg-3 & max-$\theta_{\min}$ variants:**
     [`r4_cap_57v_3rim_ns8_drawable_zerodeg3.json`](../examples/history/r4_cap_57v_3rim_ns8_drawable_zerodeg3.json)
     ($\min d_{\text{int}} = 4$, $d_{\min}/D = 1/327.9$, $\theta_{\min} = 1.41^\circ$, superseded in Round 7),
     [`r4_cap_57v_3rim_f8_max_thetamin.json`](../examples/history/r4_cap_57v_3rim_f8_max_thetamin.json)
     ($\theta_{\min} = 2.38^\circ$, superseded in Round 7 by $2.53^\circ$), and
     [`polyhedron_220v_436f_drawable_tet.json`](../examples/champions/polyhedron_220v_436f_drawable_tet.json)
     ($V = 220$, $F = 436$, top cap $d_{\min}/D = 1/120.5$, 14-bit $P$).

---

## Round 5: Sub-100 Closed 3D Polyhedra, "One Ring" Pareto Frontier, and Sub-160° Multi-Wall Breakthroughs

| File | Type | $V$ ($n_{\text{rim}}$) | $F$ | $\min d$ | Stacked? | $\theta_{\max}$ | $\log_{10}(d_{\min}/D)$ | $P / Z$ denom bits |
| :--- | :--- | ---: | ---: | ---: | :---: | ---: | ---: | ---: |
| [`r5_polyhedron_87v_170f_lens.json`](../examples/history/r5_polyhedron_87v_170f_lens.json) | Closed 3D lens (R5; R8 finite-Z cert) | **87** (3) | **170** | 3 | — | $179.9974^\circ$ | $-34.05$ / $-34.80$ | 149 / 398 |
| [`r5_polyhedron_97v_190f_one_ring_zerodeg3.json`](../examples/history/r5_polyhedron_97v_190f_one_ring_zerodeg3.json) | Closed 3D lens (R5; R8 finite-Z cert) | **97** (3) | **190** | **4** | — | $178.1699^\circ$ | $-13.24$ / $-13.13$ | 53 / 160 |
| [`r5_cap_31v_3rim_one_ring_zerodeg3.json`](../examples/history/r5_cap_31v_3rim_one_ring_zerodeg3.json) | 3-rim convex cap (R5; polished in R6) | **31** (3) | **57** | **4** | No | $168.1641^\circ$ | $-12.37$ | 48 / 40 |
| [`cap_57v_3rim_one_ring_truescale_170deg.json`](../examples/champions/cap_57v_3rim_one_ring_truescale_170deg.json) | 3-rim convex cap | 57 (3) | 109 | **4** | No | $169.9793^\circ$ | $-2.77$ | **11 / 14** |
| [`cap_93v_3rim_161deg_zerodeg3.json`](../examples/champions/cap_93v_3rim_161deg_zerodeg3.json) | 3-rim convex cap | 93 (3) | 181 | **4** | No | $161.1727^\circ$ | $-5.94$ | 27 / 37 |
| [`cap_123v_3rim_158deg_zerodeg3.json`](../examples/champions/cap_123v_3rim_158deg_zerodeg3.json) | 3-rim convex cap | 123 (3) | 241 | **4** | No | **$158.3342^\circ$** | $-7.99$ | 34 / 44 |
| [`r5_cap_120v_27rim_157deg_zerodeg3.json`](../examples/history/r5_cap_120v_27rim_157deg_zerodeg3.json) | 27-rim convex cap (R5; superseded in R7) | 120 (27) | 211 | **4** | No | **$157.7628^\circ$** | $-7.46$ | 27 / 24 |

**Key advances in Round 5:**

1. **Breaking the 100-Vertex Barrier in 3D — `87v / 170f` & `97v / 190f` Zero-Deg-3 Lens Polyhedra:**
   - Combining the Round 4 28v bent-arm cap with an **asymmetric 2-cap lens** — gluing
     a 28v top cap $C_+$ to a 62v 2-piece-immune bottom cap $C_-$ composed of a central
     hub $r$, an 8v blocker $T_3$ in sector $(C, A, r)$, and two embedded 28v bent-arm
     sub-caps $K_1, K_2$ (with $K_2$ reflected so its degree-3 rim vertex sits at $r$) —
     slashed the closed 3D record from 104v down to **87 vertices / 170 faces**
     ([`r5_polyhedron_87v_170f_lens.json`](../examples/history/r5_polyhedron_87v_170f_lens.json),
     upgraded to full 265-bit `mpmath.iv` finite-height certification in Round 8's
     [`r8_polyhedron_87v_170f_lens_r8_finite_z_certified.json`](../examples/history/r8_polyhedron_87v_170f_lens_r8_finite_z_certified.json) and superseded in Round 12 by the 245× taller zero-deg-3 [`polyhedron_87v_170f_zerodeg3_r12_finite_z_certified.json`](../examples/champions/polyhedron_87v_170f_zerodeg3_r12_finite_z_certified.json),
     **$-68.5\%$ vs. Barish's 276v**, all 14,280 exact 3D half-spaces $< 0$, exact Z3
     UNSAT on $C_+$, 1-piece $C_-$, and all three 2-piece rim splits of $C_-$).
   - Applying the exact same lens blueprint with our new 31v zero-deg-3 NS8 bent-arm cap
     ($31 + 69 - 3 = 97$) produced the first **sub-100-vertex, zero-degree-3 closed 3D
     counterexample** ([`r5_polyhedron_97v_190f_one_ring_zerodeg3.json`](../examples/history/r5_polyhedron_97v_190f_one_ring_zerodeg3.json),
     upgraded to full 216-bit `mpmath.iv` finite-height certification in Round 8's
     [`polyhedron_97v_190f_zerodeg3_r8_finite_z_certified.json`](../examples/champions/polyhedron_97v_190f_zerodeg3_r8_finite_z_certified.json),
     $V = 97$, $E = 285$, $F = 190$, $\min\deg = 4$ everywhere, $\theta_{\max} = 178.17^\circ$,
     17,860 exact 3D half-spaces $< 0$, **$-55.9\%$** vs. Round 3's 220v zero-deg-3 record).

2. **The Two-Point "One Ring" Zero-Deg-3 Pareto Frontier (`31v / 97v` vs. `57v` 1× True Scale):**
   - Replacing all three 7v stacked pockets in the 28v bent-arm cap with 8v non-stacked
     NS8 gadgets and lifting the 23v macro cap and 8v core pocket $H$ via decoupled exact
     LPs produced [`r5_cap_31v_3rim_one_ring_zerodeg3.json`](../examples/history/r5_cap_31v_3rim_one_ring_zerodeg3.json)
     (superseded in Round 6 by [`r6_cap_31v_3rim_one_ring_zerodeg3.json`](../examples/history/r6_cap_31v_3rim_one_ring_zerodeg3.json), in Round 9 by the 30v zero-`w_H2` cap [`r9_cap_30v_3rim_zerodeg3.json`](../examples/history/r9_cap_30v_3rim_zerodeg3.json), and in Round 11 by the 28v Universal-NS7 cap [`cap_28v_3rim_zerodeg3.json`](../examples/champions/cap_28v_3rim_zerodeg3.json)):
     **31 vertices / 57 faces**, **zero degree-3 vertices** ($\min d_{\text{int}} = 4$),
     $\theta_{\max} = 168.1641^\circ$, $\log_{10}(d_{\min}/D) = -12.37$ (+20.3 orders of
     magnitude better spread than the 28v stacked cap!), compact 48b/40b coordinates,
     and single-hub Mode-A UNSAT in 2.9s.
   - Pairing it with the 1× true-scale regular-triangle NS8 forced-cycle champion
     [`cap_57v_3rim_one_ring_truescale_170deg.json`](../examples/champions/cap_57v_3rim_one_ring_truescale_170deg.json)
     ($57\text{v} / 109\text{f}$, $\min d_{\text{int}} = 4$, $\theta_{\max} = 169.9793^\circ < 170^\circ$,
     $\theta_{\min} = 0.4897^\circ$, $d_{\min}/D = 1/595.0$, **11-bit $P$ / 14-bit $Z$**,
     pure `edgeScore` UNSAT with zero hub-fan witnesses) establishes the sharp two-point
     zero-deg-3 Pareto frontier dictated by the Bent-Arm $\rho$-Wall Theorem below.

3. **Shattering the NS8 `165.000°` Floor — Sub-160° Strictly Convex Multi-Wall Caps (`157.76°` & `158.33°`):**
   - Introducing $k$-wall force-child gadgets (`NS_{5k+3}` for 3-rim caps and `MW_{4k+3}`
     for multi-gon caps) smashed through NS8's $165.000^\circ$ geometric barrier on three
     verified zero-deg-3 ($\min d_{\text{int}} = 4$), pure-`edgeScore` UNSAT caps:
     - **Compact sub-162° plain 3-rim:** [`cap_93v_3rim_161deg_zerodeg3.json`](../examples/champions/cap_93v_3rim_161deg_zerodeg3.json)
       ($93\text{v} / 181\text{f}$, $6 \times \text{NS13}$, $k=2$, **$\theta_{\max} = 161.1727^\circ$**, 27b/37b).
     - **Record plain 3-rim:** [`cap_123v_3rim_158deg_zerodeg3.json`](../examples/champions/cap_123v_3rim_158deg_zerodeg3.json)
       ($123\text{v} / 241\text{f}$, $6 \times \text{NS18}$, $k=3$, **$\theta_{\max} = 158.3342^\circ$**, 34b/44b,
       beating NS8's $165^\circ$ floor by $6.67^\circ$ on a plain triangular rim via the
       **shared-$R_1$ (`r1_mid`) dual-splitter** topology).
     - **Round 5 strictly convex record (superseded in R7 by MWF31 `154.06°`):** [`r5_cap_120v_27rim_157deg_zerodeg3.json`](../examples/history/r5_cap_120v_27rim_157deg_zerodeg3.json)
       ($120\text{v} / 211\text{f}$, 27-rim, $6 \times \text{MW15}$, $k=3$, **$\theta_{\max} = 157.7628^\circ$**,
       27b/24b, $-22.24^\circ$ below $180^\circ$ and within **$0.26^\circ$** of the proven
       $157.500^\circ$ single-layer $k$-wall lower bound!).

---

## Round 6: Zero-Splitter Strictly Convex Caps, `31v` Polish, Blind & Open-Spiral Benchmarks, and Landscape Obstruction Theorems

| File | Type | $V$ ($n_{\text{rim}}$) | $F$ | $\min d_{\text{int}}$ | Z3 Mode | $\theta_{\min}$ | $\theta_{\max}$ | $d_{\min}/D$ ($\log_{10}$) | $P / Z$ bits |
| :--- | :--- | ---: | ---: | ---: | :---: | ---: | ---: | ---: | ---: |
| [`cap_54v_3rim_nosplitter_ns8_spread.json`](../examples/champions/cap_54v_3rim_nosplitter_ns8_spread.json) | **3-rim convex cap** (zero splitters, NS8) | **54** (3) | **103** | **4** | Mode A (pure) | $0.2640^\circ$ | $179.4493^\circ$ | $1/396.0$ ($-2.60$) | **10 / 24** |
| [`cap_51v_6rim_nosplitter_barish7.json`](../examples/champions/cap_51v_6rim_nosplitter_barish7.json) | **6-rim convex cap** (zero splitters, Barish7) | **51** (6) | **94** | 3 | Mode A (pure) | $0.0549^\circ$ | $179.4237^\circ$ | $1/483.1$ ($-2.68$) | **11 / 30** |
| [`r6_cap_31v_3rim_one_ring_zerodeg3.json`](../examples/history/r6_cap_31v_3rim_one_ring_zerodeg3.json) | **3-rim convex cap** (R6 polish, $\kappa_r=3.96\times 10^7$; superseded in R9 by 30v) | **31** (3) | **57** | **4** | Mode B | $0.0000^\circ$ | **$168.0213^\circ$** | $4.48\times 10^{-13}$ ($-12.35$) | 47 / 47 |
| [`abstract_cap_42v_3rim_blind_deg4.json`](../examples/champions/abstract_cap_42v_3rim_blind_deg4.json) | *Abstract* 3-rim cap (100% blind, zero Barish pockets) | **42** (3) | **79** | **4** | Mode B | $0.7777^\circ$ | $174.9207^\circ$ | **$1/153.3$ ($-2.19$)** | 14 / — |
| [`abstract_cap_22v_4rim_spread_deg4.json`](../examples/champions/abstract_cap_22v_4rim_spread_deg4.json) | *Abstract* 4-rim cap (spread champion, 7.5× wider than R2) | **22** (4) | **38** | **4** | Mode B | $0.0317^\circ$ | $179.6091^\circ$ | **$1/49.8$ ($-1.70$)** | 14 / — |
| [`abstract_cap_55v_4rim_clamshell_spiral.json`](../examples/champions/abstract_cap_55v_4rim_clamshell_spiral.json) | *Abstract* 4-rim Clamshell Open-Spiral (flat-rim liftable, abstract peak weights) | 55 (4) | 104 | 3 | Mode B | **$1.0081^\circ$** | **$169.8937^\circ$** | $1/549.8$ ($-2.74$) | 14 / — |

**Key advances in Round 6:**

1. **Zero-Splitter Strictly Convex Caps (`54v` 3-Rim & `51v` 6-Rim, Pure `edgeScore` UNSAT):**
   - Eliminating all macro splitter vertices from the forced 3-cycle architecture yields
     two compact, true-scale, strictly convex caps verified UNSAT under pure `edgeScore`
     (Mode A with empty `hub_spec`):
     - [`cap_54v_3rim_nosplitter_ns8_spread.json`](../examples/champions/cap_54v_3rim_nosplitter_ns8_spread.json):
       **54 vertices / 103 faces**, 3-rim, **zero splitters**, **zero degree-3 vertices**
       ($\min d_{\text{int}} = 4$), $d_{\min}/D = 1/396.0$ ($\log_{10} = -2.60$),
       10-bit $P$ / 24-bit $Z$, all 5,253 global concavity inequalities strictly satisfied.
     - [`cap_51v_6rim_nosplitter_barish7.json`](../examples/champions/cap_51v_6rim_nosplitter_barish7.json):
       **51 vertices / 94 faces**, 6-rim, **zero splitters**, $d_{\min}/D = 1/483.1$
       ($\log_{10} = -2.68$), 11-bit $P$ / 30-bit $Z$, all 4,512 global concavity
       inequalities strictly satisfied.
2. **Polished `31v` Zero-Deg-3 Strictly Convex Champion:**
   - Re-optimizing the 31-vertex bent-arm NS8 cap produced
     [`r6_cap_31v_3rim_one_ring_zerodeg3.json`](../examples/history/r6_cap_31v_3rim_one_ring_zerodeg3.json)
     (moving the Round 5 version to [`r5_cap_31v_3rim_one_ring_zerodeg3.json`](../examples/history/r5_cap_31v_3rim_one_ring_zerodeg3.json), superseded in Round 9 by [`r9_cap_30v_3rim_zerodeg3.json`](../examples/history/r9_cap_30v_3rim_zerodeg3.json) and in Round 11 by [`cap_28v_3rim_zerodeg3.json`](../examples/champions/cap_28v_3rim_zerodeg3.json)):
     curvature dynamic range tightens by **$6.0\times$** (from $\kappa_{\max}/\kappa_{\min} = 2.36\times 10^8$
     down to **$3.96\times 10^7$**), $\theta_{\max}$ improves from $168.1641^\circ$ to
     **$168.0213^\circ$**, and vertex separation improves slightly to $d_{\min}/D = 4.48\times 10^{-13}$
     with 47-bit $P/Z$ denominators.
3. **Non-Barish Abstract Benchmarks (Blind Search, 22v Spread, and Pocket-Free Clamshell Open-Spiral):**
   - **100% blind-discovered zero-deg-3 3-rim cap (`42v / 79f`):**
     [`abstract_cap_42v_3rim_blind_deg4.json`](../examples/champions/abstract_cap_42v_3rim_blind_deg4.json)
     contains **zero Barish pockets**, achieves $\min d_{\text{int}} = 4$,
     $d_{\min}/D = 1/153.3$, $\theta_{\min} = 0.7777^\circ$, $\theta_{\max} = 174.9207^\circ$,
     and exact Mode-B Z3 UNSAT with abstract weights.
   - **Widest `22v` zero-deg-3 abstract cap (`22v / 38f`):**
     [`abstract_cap_22v_4rim_spread_deg4.json`](../examples/champions/abstract_cap_22v_4rim_spread_deg4.json)
     achieves $d_{\min}/D = 1/49.8$ ($\log_{10} = -1.70$) — **$7.5\times$ wider** than
     Round 2's [`r2_abstract_22v_4rim_drawable.json`](../examples/history/r2_abstract_22v_4rim_drawable.json)
     ($1/371.7$) — with $\min d_{\text{int}} = 4$ and exact Mode-B Z3 UNSAT.
   - **Pocket-free Clamshell Open-Spiral (`55v / 104f`):**
     [`abstract_cap_55v_4rim_clamshell_spiral.json`](../examples/champions/abstract_cap_55v_4rim_clamshell_spiral.json)
     has $\theta_{\min} = 1.0081^\circ$, $\theta_{\max} = 169.8937^\circ$, $d_{\min}/D = 1/549.8$,
     and an exact flat-rim strictly concave geometric lift (`Z_geom_exact`, all 5,408
     face-vertex pairs strictly verified), achieving exact Mode-B Z3 UNSAT under
     abstract peak weights (illuminating the Outward Curvature-Amplification Law below).

---

## Round 7: Rigorous Macroscopic Finite-Height Certification ($Z_{\max}/D = 1/18.78$), 1:1 3D-Printable Models, Ultra-Spread Champions, and Sub-157.5° / Sub-160° Angle Breakthroughs

### Track 1 — Macroscopic Finite-Height Certified Counterexamples (`200-bit mpmath.iv` + `1:1` STL/OBJ)

| File | Type | $V$ | $F$ | $\min\deg$ | Exact 3D HS | $Z_{\max}/D$ | $d_{\min}/D$ | $\theta_{\min} / \theta_{\max}^{3\text{D}}$ | `mpmath.iv` Z3 UNSAT |
| :--- | :--- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| [`r7_cap_57v_3rim_ns8_finite_z_certified.json`](../examples/history/r7_cap_57v_3rim_ns8_finite_z_certified.json) | Finite-Z 3-rim cap (R7; superseded in R8) | 57 | 109 | **4** | 5,886 | **$0.05326 = 1/18.78$** | $1/748.0$ | $0.53^\circ / 173.73^\circ$ | 3,093 it, 120.7s + 60/60 3D |
| [`r7_polyhedron_220v_436f_regular_tet_finite_z_certified.json`](../examples/history/r7_polyhedron_220v_436f_regular_tet_finite_z_certified.json) | Finite-Z Closed 3D ($A_4$, R7; superseded in R8) | 220 | 436 | **4** | **94,612** | **$0.05326 = 1/18.78$** | $1/748.0$ | $0.53^\circ / 173.73^\circ$ | 4× congruent cap (120.7s) |
| [`r7_cap_57v_3rim_ns8_drawable_finite_z_certified.json`](../examples/history/r7_cap_57v_3rim_ns8_drawable_finite_z_certified.json) | Drawable Finite-Z cap (R7; superseded in R9) | 57 | 109 | **4** | 5,886 | **$0.03850 = 1/25.97$** | **$1/472.7$** | $0.59^\circ / 173.75^\circ$ | 1,667 it, 79.1s + 60/60 3D |
| [`r7_polyhedron_220v_436f_drawable_tet_finite_z_certified.json`](../examples/history/r7_polyhedron_220v_436f_drawable_tet_finite_z_certified.json) | Drawable Finite-Z Closed 3D (R7; superseded in R9) | 220 | 436 | **4** | **94,612** | **$0.03850 = 1/25.97$** | **$1/472.7$** | $0.59^\circ / 173.75^\circ$ | 4× congruent cap (79.1s) |

### Track 2 — Ultra-Spread Strictly Convex Champions ($\kappa = \kappa(Z)$, Global Exact `Fraction` Mode-A UNSAT)

| File | Family ($n_{\text{rim}}$) | $\min d_{\text{int}}$ | Flat Rim? | $d_{\min}/D$ ($\log_{10}$) | $\theta_{\min}$ | $\theta_{\max}$ | $P / Z$ denom bits |
| :--- | :--- | ---: | :---: | ---: | ---: | ---: | ---: |
| [`cap_57v_6rim_s8_ultra_spread.json`](../examples/champions/cap_57v_6rim_s8_ultra_spread.json) | 6-rim S8 (overall widest) | 3 | No | **$1/60.49$ ($-1.78$)** | $0.9573^\circ$ | $177.6707^\circ$ | 31 / 38 |
| [`cap_57v_3rim_s8_equil_spread.json`](../examples/champions/cap_57v_3rim_s8_equil_spread.json) | 3-rim S8 (equil widest) | 3 | Yes | **$1/101.12$ ($-2.00$)** | $0.8925^\circ$ | $177.8262^\circ$ | 25 / 40 |
| [`cap_57v_6rim_ns8_zerodeg3_spread.json`](../examples/champions/cap_57v_6rim_ns8_zerodeg3_spread.json) | 6-rim NS8 (widest $d\ge 4$) | **4** | No | **$1/75.44$ ($-1.88$)** | $0.3288^\circ$ | $179.1170^\circ$ | **1 (int)** / 33 |
| [`cap_57v_3rim_ns8_zerodeg3_spread.json`](../examples/champions/cap_57v_3rim_ns8_zerodeg3_spread.json) | 3-rim NS8 (widest 3r $d\ge 4$) | **4** | Yes | **$1/181.37$ ($-2.26$)** | $0.6790^\circ$ | $177.8865^\circ$ | 31 / 41 |
| [`cap_57v_3rim_ns8_zerodeg3_lowobtuse.json`](../examples/champions/cap_57v_3rim_ns8_zerodeg3_lowobtuse.json) | 3-rim NS8 (low obtuse $d\ge 4$) | **4** | Yes | $1/276.6$ ($-2.44$) | $1.3604^\circ$ | **$173.2016^\circ$** | **1 (int)** / 38 |
| [`cap_57v_3rim_f8_max_thetamin.json`](../examples/champions/cap_57v_3rim_f8_max_thetamin.json) | 3-rim F8 (max $\theta_{\min}$) | 3 | Yes | $1/511.5$ ($-2.71$) | **$2.5318^\circ$** | $174.7589^\circ$ | **1 (int)** / 28 |
| [`cap_57v_6rim_f8_joint_spread.json`](../examples/champions/cap_57v_6rim_f8_joint_spread.json) | 6-rim F8 (joint spread+$\theta_{\min}$) | 3 | No | **$1/258.3$ ($-2.41$)** | **$2.2193^\circ$** | $175.2761^\circ$ | **1 (int)** / 29 |
| [`cap_57v_6rim_s8_flatrim.json`](../examples/champions/cap_57v_6rim_s8_flatrim.json) | 6-rim S8 (1st flat-rim 6r) | 3 | **Yes** | $1/181.3$ ($-2.26$) | $1.4921^\circ$ | $176.3229^\circ$ | 41 / 41 |

### Track 3 — Sub-157.5° `MWF` Caps (`154.06°`) & Sub-160° Closed 3D Polyhedra (`158.34°`)

| File | Type | $V$ ($n_{\text{rim}}$) | $F$ | $\min\deg$ | Exact 3D HS / Concavity | $\theta_{\max}$ | $\log_{10}(d_{\min}/D)$ | Exact Z3 UNSAT |
| :--- | :--- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| [`r7_cap_240v_51rim_6xmwf31_k7d2_154deg.json`](../examples/history/r7_cap_240v_51rim_6xmwf31_k7d2_154deg.json) | 51-rim cap ($6\times\text{MWF31}$, R7; superseded in R8) | 240 (51) | 427 | **4** | 101,199 conc. | **$154.0598^\circ$** | $-10.24$ | 1,372 it, 460.7s |
| [`r7_cap_180v_39rim_6xmwf23_k5d1_155deg.json`](../examples/history/r7_cap_180v_39rim_6xmwf23_k5d1_155deg.json) | 39-rim cap ($6\times\text{MWF23}$, R7; superseded in R8) | 180 (39) | 319 | **4** | 56,463 conc. | **$155.2632^\circ$** | $-8.92$ | 1,063 it, 50.4s |
| [`r7_polyhedron_484v_964f_regtet_158deg.json`](../examples/history/r7_polyhedron_484v_964f_regtet_158deg.json) | Closed 3D ($4\times\text{NS18}$, R7; superseded in R8) | 484 (3) | 964 | **4** | **463,684 HS** | **$158.3351^\circ$** | $-7.84$ | 1,494 it, 292.5s |
| [`r7_polyhedron_364v_724f_regtet_161deg.json`](../examples/history/r7_polyhedron_364v_724f_regtet_161deg.json) | Closed 3D ($4\times\text{NS13}$, R7; superseded in R8) | 364 (3) | 724 | **4** | **261,364 HS** | **$160.6011^\circ$** | $-8.54$ | 843 it, 70.3s |

**Key advances in Round 7:**
1. **First Rigorously Certified Macroscopic Finite-Height Counterexamples & 1:1 3D-Printable Models:**
   - Using our standalone 200-bit outward-rounded `mpmath.iv` interval-arithmetic certifier ([`verify/certify_finite_s_v2.py`](../verify/certify_finite_s_v2.py) & [`verify/verify_finite_z_standalone.py`](../verify/verify_finite_z_standalone.py)), we rigorously certify that both the 57v equilateral NS8 cap and its 220v / 436f exact-$A_4$ regular-tetrahedron assembly have **zero non-overlapping edge unfoldings** at macroscopic physical height **$Z_{\max}/D = 0.053261 = 1/18.78$** (plus a drawable companion at $d_{\min}/D = 1/472.7$, $Z_{\max}/D = 1/25.97$). Every Z3 clause is certified in 200-bit interval arithmetic and cross-checked on 60/60 sampled cut forests via independent 200-digit exact 3D unfolding. Both models are exported at true 1:1 scale (100 mm edge, zero exaggeration) in `models/*.stl` and `models/*.obj`.
2. **Ultra-Spread Strictly Convex Frontier:**
   - Pushed 1× true-scale strictly convex drawability to **$d_{\min}/D = 1/60.49$** (6-rim S8), **$1/101.12$** (3-rim equilateral flat-rim S8), **$1/75.44$** (6-rim zero-deg-3 integer grid), **$1/181.37$** (3-rim zero-deg-3 flat-rim), **$\theta_{\min} = 2.5318^\circ$** (3-rim F8 integer grid), and achieved the first 100% flat-rim ($Z_{\text{rim}} = 0$) 6-rim counterexample (`1/181.32`).
3. **Shattering the `157.500°` Single-Layer Floor (`154.060°`) & First Sub-`160°` Closed 3D Polyhedron (`158.335°`):**
   - Diagonal-flipped multi-layer $k$-wall gadgets (`MWF_{4k+3}`) shatter Round 5's $157.500^\circ$ floor by **$3.44^\circ$** down to **$154.0598^\circ$** (`240v / 427f`, 51-rim, $\min d_{\text{int}} = 4$), while exact $T_d$-congruent $4 \times \text{NS18}$ regular-tetrahedron assembly achieves the first closed 3D strictly convex counterexample below $160^\circ$ (**$158.3351^\circ$**, `484v / 964f`, $\min\deg = 4$, 463,684 exact 3D half-spaces $< 0$).

---

## Round 8: Macroscopic Finite-Height Push ($Z_{\max}/D = 1/9.10$), Finite-Z Certified `97v`/`87v` Lenses, Sub-155° Closed 3D (`154.56°`), Sub-152° Open Cap (`151.95°`), & Finite-Z Sub-165° "One Ring" Flagships

### Track 1 — Macroscopic Finite-Height Push ($1/9.10$) & Certified `97v` / `87v` Lenses (`verify_r8_finite_z.py`)

| File | Type | $V$ | $F$ | $\min\deg$ | Exact 3D HS | Height Ratio | $d_{\min}/D$ | $\theta_{\min} / \theta_{\max}^{3\text{D}}$ | `mpmath.iv` Certification |
| :--- | :--- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| [`r8_cap_57v_3rim_ns8_finite_z_certified.json`](../examples/history/r8_cap_57v_3rim_ns8_finite_z_certified.json) | Finite-Z 3-rim cap (R8; superseded in R9) | 57 | 109 | **4** | 5,886 | **$Z_{\max}/D = 1/9.10$** | $1/546.7$ | $0.32^\circ / 177.19^\circ$ | 216b `iv` UNSAT + 60/60 3D |
| [`r8_polyhedron_220v_436f_regular_tet_finite_z_certified.json`](../examples/history/r8_polyhedron_220v_436f_regular_tet_finite_z_certified.json) | Finite-Z Closed 3D ($A_4$, R8; superseded in R9) | 220 | 436 | **4** | **94,612** | **$Z_{\max}/D = 1/9.10$** | $1/546.7$ | $0.32^\circ / 177.19^\circ$ | 4× congruent cap (93.3s) |
| [`polyhedron_97v_190f_zerodeg3_r8_finite_z_certified.json`](../examples/champions/polyhedron_97v_190f_zerodeg3_r8_finite_z_certified.json) | Finite-Z Closed Lens | **97** | **190** | **4** | **17,860** | **$H_{\text{tot}}/D = 1/17,751$** | $-13.24$ | $0.00^\circ / 178.17^\circ$ | ALL 5 Z3 cases 216b `iv` UNSAT |
| [`r8_polyhedron_87v_170f_lens_r8_finite_z_certified.json`](../examples/history/r8_polyhedron_87v_170f_lens_r8_finite_z_certified.json) | Finite-Z Closed Lens (R8 deg-3; superseded in R12 by `d≥4`) | **87** | **170** | 3 | **14,280** | **$H_{\text{tot}}/D = 1.02\times 10^{-12}$** | $-34.05$ | $0.00^\circ / 179.997^\circ$ | ALL 5 Z3 cases 265b `iv` UNSAT |

### Track 2 — Sub-155° Closed 3D (`154.56°`, `SNSF34`) & Sub-152° Open Cap (`151.95°`, `MWF63`)

| File | Type | $V$ ($n_{\text{rim}}$) | $F$ | $\min\deg$ | Exact 3D HS / Concavity | $\theta_{\max}$ | $\log_{10}(d_{\min}/D)$ | Exact Z3 UNSAT |
| :--- | :--- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| [`r8_polyhedron_868v_1732f_regtet_snsf34_154deg.json`](../examples/history/r8_polyhedron_868v_1732f_regtet_snsf34_154deg.json) | Closed 3D ($4\times\text{SNSF34}$ RegTet, R8; superseded in R9) | 868 (3) | 1,732 | **4** | **1,498,180 HS** | **$154.5560^\circ$** | $-12.88$ | Pure `edgeScore` UNSAT |
| [`cap_480v_99rim_6xmwf63_k15d6_151deg.json`](../examples/champions/cap_480v_99rim_6xmwf63_k15d6_151deg.json) | 99-rim cap ($6\times\text{MWF63}$, $k=15, d=6$) | 480 (99) | 859 | **4** | **409,743 conc.** | **$151.9502^\circ$** | $-27.16$ | Pure `edgeScore` UNSAT (811.7s) |
| [`r8_cap_420v_87rim_6xmwf55_k13d5_152deg.json`](../examples/history/r8_cap_420v_87rim_6xmwf55_k13d5_152deg.json) | 87-rim cap ($6\times\text{MWF55}$, $k=13, d=5$) | 420 (87) | 751 | **4** | 313,167 conc. | $152.2706^\circ$ | $-23.11$ | Pure `edgeScore` UNSAT |
| [`r8_cap_360v_75rim_6xmwf47_k11d4_152deg.json`](../examples/history/r8_cap_360v_75rim_6xmwf47_k11d4_152deg.json) | 75-rim cap ($6\times\text{MWF47}$, $k=11, d=4$) | 360 (75) | 643 | **4** | 229,551 conc. | $152.6722^\circ$ | $-19.77$ | Pure `edgeScore` UNSAT |
| [`cap_300v_63rim_6xmwf39_k9d3_153deg.json`](../examples/champions/cap_300v_63rim_6xmwf39_k9d3_153deg.json) | 63-rim cap ($6\times\text{MWF39}$, $k=9, d=3$) | 300 (63) | 535 | **4** | 158,895 conc. | **$153.2286^\circ$** | $-16.72$ | Pure `edgeScore` UNSAT (218.5s) |

### Track 3 — Finite-Height Sub-165° & 1× Printable "One Ring" Flagships (`verify_onering_standalone.py`)

| File | Type | $V$ | $F$ | $\min\deg$ | Exact 3D HS | $Z_{\max}/D$ | $d_{\min}/D$ | $\theta_{\min} / \theta_{\max}^{3\text{D}}$ | 200-bit `mpmath.iv` |
| :--- | :--- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| [`polyhedron_flagship2_93v_364v_sub165_certified.json`](../examples/champions/polyhedron_flagship2_93v_364v_sub165_certified.json) | Finite-Z Closed 3D ($4\times\text{NS13}$) | 364 | 724 | **4** | **261,364** | **$1/51.70$** | $1/1803$ | $0.26^\circ /$ **$164.59^\circ$** | 888 it, 270.7s + 60/60 3D |
| [`cap_flagship2_93v_364v_sub165_certified.json`](../examples/champions/cap_flagship2_93v_364v_sub165_certified.json) | Finite-Z 93v Cap ($6\times\text{NS13}$) | 93 | 181 | **4** | 16,290 | **$1/51.70$** | $1/1804$ | $0.26^\circ /$ **$164.59^\circ$** | 888 it, 270.7s + 60/60 3D |
| [`polyhedron_flagship1b_57v_220v_truescale169_certified.json`](../examples/champions/polyhedron_flagship1b_57v_220v_truescale169_certified.json) | Finite-Z Closed 3D ($4\times\text{NS8}$) | 220 | 436 | **4** | 94,612 | **$1/29.86$** | **$1/660$** | **$0.51^\circ / 169.38^\circ$** | 977 it, 74.8s + 60/60 3D |
| [`cap_flagship1b_57v_220v_truescale169_certified.json`](../examples/champions/cap_flagship1b_57v_220v_truescale169_certified.json) | Finite-Z 57v Cap ($6\times\text{NS8}$) | 57 | 109 | **4** | 5,886 | **$1/29.86$** | **$1/661$** | **$0.51^\circ / 169.38^\circ$** | 977 it, 74.8s + 60/60 3D |
| [`polyhedron_flagship1a_57v_220v_sub168_certified.json`](../examples/champions/polyhedron_flagship1a_57v_220v_sub168_certified.json) | Finite-Z Closed 3D ($4\times\text{NS8}$) | 220 | 436 | **4** | 94,612 | **$1/48.93$** | $1/1430$ | $0.22^\circ /$ **$167.84^\circ$** | 543 it, 37.3s + 60/60 3D |
| [`cap_flagship1a_57v_220v_sub168_certified.json`](../examples/champions/cap_flagship1a_57v_220v_sub168_certified.json) | Finite-Z 57v Cap ($6\times\text{NS8}$) | 57 | 109 | **4** | 5,886 | **$1/48.93$** | $1/1431$ | $0.22^\circ /$ **$167.84^\circ$** | 543 it, 37.3s + 60/60 3D |

---

## Round 9: Zero-Deg-3 `30v/94v/112v` Records, Physical-3D `1/5.27` (`2.003×` Vol) & Hand-Holdable `1/8.33` Counterexamples, `151.848°` Closed 3D `SNSF-Q86`, & Exact `150.000°` Obstructions

### Track 1 — Zero-Deg-3 Vertex-Count Records (`30v` Cap, `94v` Closed Lens, `112v` True Regular Tetrahedron)

| File | Type | $V$ | $E$ | $F$ | $\min\deg$ | Exact HS / Concavity | $\theta_{\max}$ | Exact Z3 UNSAT + 300-dps 3D |
| :--- | :--- | ---: | ---: | ---: | ---: | ---: | ---: | :--- |
| [`r9_cap_30v_3rim_zerodeg3.json`](../examples/history/r9_cap_30v_3rim_zerodeg3.json) | 3-rim convex cap (zero-`w_H2` mirrored-NS8; superseded in R11 by `28v`) | **30** | 84 | **55** | **4** | 1,485 conc. | $179.5000^\circ$ | Mode B (`2.63s`) & Mode C (`4.12s`) UNSAT |
| [`r9_polyhedron_94v_184f_zerodeg3.json`](../examples/history/r9_polyhedron_94v_184f_zerodeg3.json) | Closed 3D lens (`30v` + `67v`; R10 finite-Z cert) | **94** | 276 | **184** | **4** | **16,744 HS** | $179.7856^\circ$ | ALL 5 Dual-Tree Z3 UNSAT + 60/60 300-dps |
| [`r9_polyhedron_112v_220f_regtet_zerodeg3.json`](../examples/history/r9_polyhedron_112v_220f_regtet_zerodeg3.json) | Closed 3D True Regular Tet ($4\times 30\text{v}$; R10 finite-Z cert) | **112** | 330 | **220** | **4** | **23,980 HS** | $179.5000^\circ$ | 4× congruent Mode B/C UNSAT + 60/60 300-dps |

### Track 2 — Physical-3D "Hand-Holdable" One Ring & `Z_max/D = 1/5.27` (`2.003×` Vol) Domed Tetrahedron (`verify_r9_physical.py`)

| File | Type | $V$ | $F$ | $\min\deg$ | Vol / Flat Tet | $Z_{\max}/D$ | $d_{\min}/D$ | $\theta_{\min} / \theta_{\max}^{3\text{D}}$ | 216-bit `mpmath.iv` + 80-dps |
| :--- | :--- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | :--- |
| [`r9_polyhedron_220v_436f_ns8_tall_domed_certified.json`](../examples/history/r9_polyhedron_220v_436f_ns8_tall_domed_certified.json) | Tallest Domed Closed 3D ($A_4$, R9; superseded in R10) | 220 | 436 | **4** | **$2.0035\times$** | **$1/5.27$** ($\Theta=31.7^\circ$) | $1/2174$ | $0.16^\circ / 178.61^\circ$ | 2,400e + 291f, 82.1s + 60/60 3D |
| [`r9_cap_57v_ns8_tall_domed_certified.json`](../examples/history/r9_cap_57v_ns8_tall_domed_certified.json) | Tallest Domed 57v Cap (R9; superseded in R10) | 57 | 109 | **4** | — | **$1/5.27$** | $1/2174$ | $0.16^\circ / 178.61^\circ$ | 216b `iv` UNSAT + 60/60 3D |
| [`polyhedron_220v_436f_ns8_r9_physical_zm12_certified.json`](../examples/champions/polyhedron_220v_436f_ns8_r9_physical_zm12_certified.json) | Hand-Holdable Physical 3D ($A_4$, 1:1 STL) | 220 | 436 | **4** | **$1.6133\times$** | **$1/8.33$** ($\Theta=13.0^\circ$) | **$1/293.4$** | **$1.06^\circ / 174.56^\circ$** | 3,644e + 12f, 145s + 60/60 3D |
| [`cap_57v_ns8_r9_physical_zm12_certified.json`](../examples/champions/cap_57v_ns8_r9_physical_zm12_certified.json) | Hand-Holdable 57v Cap (+ hairline SVG) | 57 | 109 | **4** | — | **$1/8.33$** | **$1/293.4$** | **$1.06^\circ / 174.56^\circ$** | 216b `iv` UNSAT + 60/60 3D |
| [`polyhedron_220v_436f_f8_r9_physical_certified.json`](../examples/champions/polyhedron_220v_436f_f8_r9_physical_certified.json) | Fat-Angle Pure Edge-Only 3D (0 fans, 1:1 STL) | 220 | 436 | 3 | **$1.3957\times$** | **$1/13.52$** ($\Theta=5.65^\circ$) | **$1/425.1$** | **$2.17^\circ / 174.83^\circ$** | 1,323e + **0f**, **43.0s** + 60/60 3D |
| [`cap_57v_f8_r9_physical_certified.json`](../examples/champions/cap_57v_f8_r9_physical_certified.json) | Fat-Angle Pure Edge-Only 57v Cap (+ hairline SVG) | 57 | 109 | 3 | — | **$1/13.52$** | **$1/425.1$** | **$2.17^\circ / 174.83^\circ$** | 216b `iv` UNSAT (**0 fans**) |

### Track 3 — `151.848°` Closed 3D Regular Tetrahedron (`SNSF-Q_{5k+6}`) Ladder

| File | Gadget | $V$ | $E$ | $F$ | Cap $V / F$ | Exact 3D Half-Spaces | $\theta_{\max}^{\text{flat}}$ | $\theta_{\max}^{3\text{D}}$ |
| :--- | :--- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| [`polyhedron_2116v_4228f_regtet_snsfq86_k16d6_151deg.json`](../examples/champions/polyhedron_2116v_4228f_regtet_snsfq86_k16d6_151deg.json) | **`SNSF-Q86`** ($k=16, d=6, n_s=3$) | **2,116** | 6,342 | **4,228** | 531 / 1,057 | **8,933,764** | **$151.8474^\circ$** | **$151.8485^\circ$** |
| [`r9_polyhedron_1636v_3268f_regtet_snsfq66_k12d4_152deg.json`](../examples/history/r9_polyhedron_1636v_3268f_regtet_snsfq66_k12d4_152deg.json) | `SNSF-Q66` ($k=12, d=4, n_s=2$) | 1,636 | 4,902 | 3,268 | 411 / 817 | 5,336,644 | $152.4109^\circ$ | $152.4119^\circ$ |
| [`polyhedron_1156v_2308f_regtet_snsfq46_k8d2_153deg.json`](../examples/champions/polyhedron_1156v_2308f_regtet_snsfq46_k8d2_153deg.json) | `SNSF-Q46` ($k=8, d=2, n_s=1$) | 1,156 | 3,462 | 2,308 | 291 / 577 | 2,661,124 | $153.6031^\circ$ | **$153.6047^\circ$** |

---

## Round 10: Tallest Super-Dome (`Z_max/D = 1/5.13`), `55.3×` Tactile Dihedral Champions, Sealed `150.000°` Obstructions, & Finite-Z Certified `94v` / `112v`

### Track 1 — Tallest Certified Super-Dome (`1/5.13`) & `55.3×` Tactile Dihedral Champions (`verify_r10_superdome.py`)

| File | Type | $V$ | $F$ | $\min\deg$ | Vol / Flat Tet | $Z_{\max}/D$ | $\delta_{\min}$ / $\kappa_{\text{ratio}}$ | $d_{\min}/D$ & $\theta_{3\text{D}}$ | 216-bit `mpmath.iv` + 80-dps |
| :--- | :--- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | :--- |
| [`r10_polyhedron_220v_436f_ns8_r10_tall_superdome_certified.json`](../examples/history/r10_polyhedron_220v_436f_ns8_r10_tall_superdome_certified.json) | Tallest Super-Dome 3D (R10; superseded in R11 by `1/4.884`) | 220 | 436 | **4** | **$2.0023\times$** | **$1/5.13$** ($\Theta=31.66^\circ$) | $5.74\text{e-}6^\circ$ / $10^{11.92}$ | $1/2174$, $[0.16^\circ, 178.61^\circ]$ | 2,696e + 228x + 287f, 74.4s + 60/60 3D |
| [`r10_cap_57v_ns8_r10_tall_superdome_certified.json`](../examples/history/r10_cap_57v_ns8_r10_tall_superdome_certified.json) | Tallest Super-Dome 57v Cap (R10; superseded in R11) | 57 | 109 | **4** | — | **$1/5.13$** | $5.74\text{e-}6^\circ$ / $10^{11.92}$ | $1/2174$, $[0.16^\circ, 178.61^\circ]$ | 216b `iv` UNSAT + 60/60 3D |
| [`r10_polyhedron_220v_436f_ns8_r10_tactile_dihedral_certified.json`](../examples/history/r10_polyhedron_220v_436f_ns8_r10_tactile_dihedral_certified.json) | Tactile-Dihedral 3D ($55.3\times$ $\delta_{\min}$; superseded in R11 by `101.5×`) | 220 | 436 | **4** | **$1.6539\times$** | **$1/8.33$** ($\Theta=13.66^\circ$) | **$1.526\text{e-}3^\circ$** / **$10^{7.07}$** | **$1/325.9$**, $[0.78^\circ, 176.00^\circ]$ | 216b `iv` UNSAT + 60/60 3D |
| [`r10_cap_57v_ns8_r10_tactile_dihedral_certified.json`](../examples/history/r10_cap_57v_ns8_r10_tactile_dihedral_certified.json) | Tactile-Dihedral 57v Cap (R10; superseded in R11) | 57 | 109 | **4** | — | **$1/8.33$** | **$1.526\text{e-}3^\circ$** / **$10^{7.07}$** | **$1/325.9$**, $[0.78^\circ, 176.00^\circ]$ | 216b `iv` UNSAT + 60/60 3D |
| [`polyhedron_220v_436f_ns8_r10_tactile_fat1x_certified.json`](../examples/champions/polyhedron_220v_436f_ns8_r10_tactile_fat1x_certified.json) | Tactile Fat-1× Edge-Only 3D (**0 fans**, 1:1 STL) | 220 | 436 | **4** | **$1.6212\times$** | **$1/8.33$** ($\Theta=13.07^\circ$) | **$5.359\text{e-}4^\circ$** / **$10^{7.94}$** | **$1/312.8$**, **$[1.05^\circ, 174.64^\circ]$** | 4,237e + 162x + **0f**, 84.2s + 60/60 3D |
| [`cap_57v_ns8_r10_tactile_fat1x_certified.json`](../examples/champions/cap_57v_ns8_r10_tactile_fat1x_certified.json) | Tactile Fat-1× Edge-Only 57v Cap (+ hairline SVG) | 57 | 109 | **4** | — | **$1/8.33$** | **$5.359\text{e-}4^\circ$** / **$10^{7.94}$** | **$1/312.8$**, **$[1.05^\circ, 174.64^\circ]$** | 216b `iv` UNSAT (**0 fans**) |

### Track 2 — Sealing the `150.000°` Strictly Convex Barrier (Two Exact Obstruction Theorems + C++17 & Z3 Audits)

- Proved both final unsearched loopholes around $150.000^\circ$ closed: the **3D Spherical-Gauss-Map Anti-Delaunay Obstruction Theorem** (blocking finite-height equatorial curvature compression whenever any acute 3D blocking turn is preserved) and the **General Mode B Dichotomy & 4-Line Acute-Cap Theorem** (proving Interior + Rim Mode B cannot bypass Mode A / anti-Delaunay domination at $s \to 0^+$), backed by 293 macroscopic $< 150^\circ$ 3D shapes, C++17 CEGAR minimax optimization, 100,000 random-fan checks, 106 $< 149.5^\circ$ Z3 caps, and 4 free-form SA optima (`0` counterexamples found). See Theorems 23–24 below and [`figures/r10_macro3d_nonlocal_barrier.svg`](../figures/r10_macro3d_nonlocal_barrier.svg), [`figures/r10_modeB_and_cegar3d_audit.svg`](../figures/r10_modeB_and_cegar3d_audit.svg).

### Track 3 — Finite-Height Certified `94v` Zero-Deg-3 Lens & `112v` Regular Tetrahedron (`audit_r10_noncap_small_v.py`)

| File | Type | $V$ | $E$ | $F$ | $\min\deg$ | Exact 3D HS | Certified Height | 266-bit `mpmath.iv` + 300-dps Closed 3D |
| :--- | :--- | ---: | ---: | ---: | ---: | ---: | ---: | :--- |
| [`r10_polyhedron_94v_184f_zerodeg3_r10_finite_z_certified.json`](../examples/history/r10_polyhedron_94v_184f_zerodeg3_r10_finite_z_certified.json) | Finite-Z Zero-Deg-3 Lens (`30v` + `67v`, R10; superseded in R12 by `87v`) | **94** | 276 | **184** | **4** | **16,744** | **$H_{\text{tot}}/D = 5.005\times 10^{-10}$** | ALL 5 Z3 cases `UNSAT` (`wr=0.7960`) + 60/60 300-dps full 3D |
| [`r10_polyhedron_112v_220f_regtet_zerodeg3_r10_finite_z_certified.json`](../examples/history/r10_polyhedron_112v_220f_regtet_zerodeg3_r10_finite_z_certified.json) | Finite-Z True Regular Tet ($4\times 30\text{v}$, R10; superseded in R12 by `104v`) | **112** | 330 | **220** | **4** | **23,980** | **$Z_{\max}/D = 2.449\times 10^{-10}$** | 4× congruent `UNSAT` (`wr=0.3029`, 33.6s) + 60/60 300-dps full 3D |

---

## Round 11: Breaking `Z_max/D > 1/5` (`1/4.884`), Complete Elimination of the Degree-3 Penalty (`28v / 87v / 104v`), Four Exact `150.000°` Sealing Theorems, & `101.5×` Tactile / `208v` Zero-Splitter Macroscopic 3D Champions

### Track 1 — First `Z_max/D > 1/5` Certified Super-Dome (`1/4.884`, `2.0181×` Vol) & `HEX6` Even-Polygon 2-Hub Shielding (`verify_r11_superdome.py`)

| File | Type | $V$ | $F$ | $\min\deg$ | Vol / Flat Tet | $Z_{\max}/D$ | $\delta_{\min}$ / $\kappa_{\text{ratio}}$ | $d_{\min}/D$ & $\theta_{3\text{D}}$ | 216-bit `mpmath.iv` + 80-dps |
| :--- | :--- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | :--- |
| [`r11_polyhedron_220v_436f_ns8_r11_superdome_zm2048_certified.json`](../examples/history/r11_polyhedron_220v_436f_ns8_r11_superdome_zm2048_certified.json) | First `>1/5` Certified 3D (R11; superseded in R12 by `196v` `1/4.237`) | 220 | 436 | **4** | **$2.0181\times$** | **$0.20475 = 1/4.884$** ($\Theta=32.43^\circ$) | $2.64\text{e-}5^\circ$ / $10^{10.93}$ | $1/1312.6$, $[0.17^\circ, 178.53^\circ]$ | 2,962e + 417x + 162f, 78.6s (`wr=0.8808`) + 60/60 3D |
| [`r11_cap_57v_ns8_r11_superdome_zm2048_certified.json`](../examples/history/r11_cap_57v_ns8_r11_superdome_zm2048_certified.json) | First `>1/5` Certified 57v Cap (R11; superseded in R12) | 57 | 109 | **4** | — | **$0.20475 = 1/4.884$** | $2.64\text{e-}5^\circ$ / $10^{10.93}$ | $1/1312.6$, $[0.17^\circ, 178.53^\circ]$ | 216b `iv` UNSAT + 60/60 3D |

### Track 2 — Zero-Deg-3 Parity Across All 3 Families (`28v` Cap, `87v` Lens, `104v` Regular Tet — Universal `NS7` + Homotopy Wide `NS8`, `audit_r11_coupled.py`)

| File | Type | $V$ | $E$ | $F$ | $\min\deg$ | Exact HS / Concavity | $\theta_{\max}$ | Exact Z3 UNSAT + 300-dps 3D |
| :--- | :--- | ---: | ---: | ---: | ---: | ---: | ---: | :--- |
| [`cap_28v_3rim_zerodeg3.json`](../examples/champions/cap_28v_3rim_zerodeg3.json) | **3-Rim Convex Cap** (Universal NS7 + Wide NS8, **ties 28v!**) | **28** | 78 | **51** | **4** | 1,275 conc. | $179.8129^\circ$ | Mode B (`2.52s`) & Mode C (`3.03s`) UNSAT |
| [`r11_cap_29v_3rim_zerodeg3.json`](../examples/history/r11_cap_29v_3rim_zerodeg3.json) | 3-Rim Convex Cap (R11 intermediate stepping stone) | 29 | 81 | 53 | **4** | 1,378 conc. | $179.5000^\circ$ | Mode B (`2.85s`) & Mode C (`3.50s`) UNSAT |
| [`r11_polyhedron_87v_170f_zerodeg3.json`](../examples/history/r11_polyhedron_87v_170f_zerodeg3.json) | Closed 3D Lens (`28v` + `62v`, R11 asymptotic; R12 finite-Z cert) | **87** | 255 | **170** | **4** | **14,280 HS** | $179.9993^\circ$ | ALL 5 Dual-Tree Z3 UNSAT + 60/60 300-dps full 3D |
| [`r11_polyhedron_104v_204f_regtet_zerodeg3.json`](../examples/history/r11_polyhedron_104v_204f_regtet_zerodeg3.json) | Closed 3D Regular Tet ($4\times 28\text{v}$, R11 asymptotic; R12 finite-Z cert) | **104** | 306 | **204** | **4** | **20,604 HS** | $179.9671^\circ$ | 4× congruent Mode B/C UNSAT + 60/60 300-dps full 3D |

### Track 3 — Four New Exact `150.000°` Sealing Theorems (Inside-Out A1–A2 & 3D Swing-Door / Detachment B1–B2)

- Closed the last two unviolated hypotheses around `150.000°`: **Inside-Out ($K_{\text{outer}} \gg K_{\text{inner}}$) caps** via **Theorem A1** (Complete Rim Mode B & Single-Child Case 1 Subsumption by Mode A, `0 / 200,000` violations) and **Theorem A2** (Direct-Rim-Exit Neutralization & Outer-Counterweight Dilemma, `0 / 35` `< 148°` caps UNSAT), and **Macroscopic 3D Swing-Door Blockers** via **Theorem B1** (Exact Dual-Distance Hierarchy: $d=2$ impossible, $d=3 \ge 146.55^\circ$, $d=4 \ge 138.93^\circ$, $d=5 \ge 131.80^\circ$, plus 80-dps certified `128.276°` Single Pure Swing-Door Champion with `144/144` exact Fraction half-spaces `> 0`) and **Obstruction B2** (Cantilever-Detachment disarming `17/22 = 77.3%` of single-edge reroutes and leaving `42.3%–80.7%` random survival across `0 / 13` adversarial C++17 3D CEGAR runs). See Theorems 29–30 below and [`figures/r11_attackA_insideout_obstruction.svg`](../figures/r11_attackA_insideout_obstruction.svg), [`figures/r11_attackB_swingdoor_and_detachment.svg`](../figures/r11_attackB_swingdoor_and_detachment.svg).

### Track 4 — `101.5×` Tactile Dihedral, Lowest-`κ` Pure-Edge (`10^6.185`), First Macroscopic `54v` Zero-Splitter `208v` Tet, & `5.94×` Tactile `F8` (`verify_r11_tactile.py`)

| File | Type | $V$ | $F$ | $\min\deg$ | Vol / Flat Tet | $Z_{\max}/D$ | $\delta_{\min}$ / $\kappa_{\text{ratio}}$ | $d_{\min}/D$ & $\theta_{3\text{D}}$ | 216-bit `mpmath.iv` + 80-dps |
| :--- | :--- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | :--- |
| [`polyhedron_220v_436f_r11_ns8_tactile_zm09_certified.json`](../examples/champions/polyhedron_220v_436f_r11_ns8_tactile_zm09_certified.json) | **Tactile-Dihedral Champion** (`101.5×` R9, **0 fans**, 1:1 STL) | 220 | 436 | **4** | $1.5239\times$ | $1/11.11$ ($\Theta=8.67^\circ$) | **$2.802\text{e-}3^\circ$** / **$10^{6.361}$** | **$1/398.3$**, $[0.77^\circ, 175.32^\circ]$ | 2,508e + 51x + **0f**, 67.6s + 65/65 3D |
| [`cap_57v_r11_ns8_tactile_zm09_certified.json`](../examples/champions/cap_57v_r11_ns8_tactile_zm09_certified.json) | Tactile-Dihedral 57v Cap (+ hairline SVG) | 57 | 109 | **4** | — | $1/11.11$ | **$2.802\text{e-}3^\circ$** / **$10^{6.361}$** | $1/398.3$, $[0.77^\circ, 175.32^\circ]$ | 216b `iv` UNSAT (**0 fans**) |
| [`polyhedron_220v_436f_r11_ns8_lowkappa_zm05_certified.json`](../examples/champions/polyhedron_220v_436f_r11_ns8_lowkappa_zm05_certified.json) | **Lowest-$\kappa$ Pure-Edge 3D** (`0 ext / 0 fan`, 1:1 STL) | 220 | 436 | **4** | $1.2993\times$ | $1/20.00$ ($\Theta=2.88^\circ$) | **$1.820\text{e-}3^\circ$** / **$10^{6.185}$** | $1/415.2$, $[0.76^\circ, 176.05^\circ]$ | 1,930e + **0x + 0f**, 69.7s + 65/65 3D |
| [`cap_57v_r11_ns8_lowkappa_zm05_certified.json`](../examples/champions/cap_57v_r11_ns8_lowkappa_zm05_certified.json) | Lowest-$\kappa$ Pure-Edge 57v Cap (+ hairline SVG) | 57 | 109 | **4** | — | $1/20.00$ | **$1.820\text{e-}3^\circ$** / **$10^{6.185}$** | $1/415.2$, $[0.76^\circ, 176.05^\circ]$ | 216b `iv` UNSAT (**0 ext / 0 fan**) |
| [`polyhedron_208v_412f_r11_54v_nosplitter_zm08_certified.json`](../examples/champions/polyhedron_208v_412f_r11_54v_nosplitter_zm08_certified.json) | **First Macroscopic `54v` 0-Splitter Tet** (**0 fans**, 1:1 STL) | **208** | **412** | **4** | **$1.4850\times$** | **$1/12.50$** ($\Theta=8.54^\circ$) | $2.04\text{e-}5^\circ$ / $10^{9.47}$ | $1/414.6$, $[0.13^\circ, 179.52^\circ]$ | 84,460 HS, 2,194e + 39x + **0f**, 50.8s + 60/60 3D |
| [`cap_54v_r11_54v_nosplitter_zm08_certified.json`](../examples/champions/cap_54v_r11_54v_nosplitter_zm08_certified.json) | Macroscopic `54v` Zero-Splitter Cap (+ hairline SVG) | **54** | **103** | **4** | — | **$1/12.50$** | $2.04\text{e-}5^\circ$ / $10^{9.47}$ | $1/414.6$, $[0.13^\circ, 179.52^\circ]$ | 216b `iv` UNSAT (**0 fans**) |
| [`polyhedron_220v_436f_r11_f8_tactile_zm035_certified.json`](../examples/champions/polyhedron_220v_436f_r11_f8_tactile_zm035_certified.json) | **Tactile Pure-Edge `F8` 3D** (`5.94×` $\delta_{\min}$, 1:1 STL) | 220 | 436 | 3 | $1.2002\times$ | $1/28.57$ ($\Theta=1.42^\circ$) | **$3.757\text{e-}4^\circ$** / **$10^{7.556}$** | $1/794.8$, **$[1.45^\circ, 176.05^\circ]$** | 1,326e + **0x + 0f**, 32.8s + 65/65 3D |
| [`cap_57v_r11_f8_tactile_zm035_certified.json`](../examples/champions/cap_57v_r11_f8_tactile_zm035_certified.json) | Tactile Pure-Edge `F8` 57v Cap (+ hairline SVG) | 57 | 109 | 3 | — | $1/28.57$ | **$3.757\text{e-}4^\circ$** / **$10^{7.556}$** | $1/794.8$, **$[1.45^\circ, 176.05^\circ]$** | 216b `iv` UNSAT (**0 ext / 0 fan**) |

---

## Round 12: First Sub-200v (`196v / 388f`) Macroscopic Super-Dome World Record (`Z_max/D = 1/4.237`, `Vol = 2.1742×`, `Θ = 41.02°`, `0` Fans!), Rim-Subtension Dichotomy, 266-Bit Finite-Z `87v` & `104v` (`min_deg = 4`), & Exhaustive `28v` Sharpness Theorems

### Track 1 — Sub-200v `51v NS7` Super-Dome (`196v / 388f`, `Z_max/D = 0.23600 = 1/4.237`, `0` Fans!) & Rim-Subtension Dichotomy (`verify_r12_superdome.py`, `verify_pent5_dichotomy.py`)

| File | Type | $V$ | $F$ | $\min\deg$ | Vol / Flat Tet | $Z_{\max}/D$ | $\Theta_{\text{cap}}$ | Exact 3D HS | 216-bit `mpmath.iv` + 80-dps |
| :--- | :--- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | :--- |
| [`polyhedron_196v_ns7_r12_sub200_zm2360_certified.json`](../examples/champions/polyhedron_196v_ns7_r12_sub200_zm2360_certified.json) | **All-Time Tallest & 1st Sub-200v Macro 3D** ($4\times 51\text{v NS7}$, **0 fans**, 1:1 STL) | **196** | **388** | **4** | **$2.1742\times$** | **$0.23600 = 1/4.237$** | **$41.02^\circ$** | **74,884** | `1 iter`, 1,715e + 1,512x + **0f + 0 T4** (`wr=0.9287`, 37.8s) + 60/60 3D |
| [`cap_51v_ns7_r12_sub200_zm2360_certified.json`](../examples/champions/cap_51v_ns7_r12_sub200_zm2360_certified.json) | **All-Time Tallest & Smallest Macro Cap** (`51v NS7`, + hairline SVG) | **51** | **97** | **4** | — | **$0.23600 = 1/4.237$** | **$41.02^\circ$** | 4,656 | 216b `iv` UNSAT (**0 fans, 0 T4**) + 60/60 3D |
| [`r12_polyhedron_196v_ns7_r12_sub200_zm2280_certified.json`](../examples/history/r12_polyhedron_196v_ns7_r12_sub200_zm2280_certified.json) | Sub-200v `196v` Super-Dome milestone (`Z/D = 0.228`) | 196 | 388 | **4** | $2.1419\times$ | $0.22800 = 1/4.386$ | $39.09^\circ$ | 74,884 | 216b `iv` UNSAT + 60/60 3D |
| [`r12_polyhedron_196v_ns7_r12_sub200_zm2150_certified.json`](../examples/history/r12_polyhedron_196v_ns7_r12_sub200_zm2150_certified.json) | Sub-200v `196v` Super-Dome milestone (`Z/D = 0.215`) | 196 | 388 | **4** | $2.0925\times$ | $0.21500 = 1/4.651$ | $36.07^\circ$ | 74,884 | 216b `iv` UNSAT + 60/60 3D |

### Track 2 — 266-Bit Finite-Height Certification of All-Time Zero-Deg-3 World Records (`87v` Lens & `104v` Regular Tet, `audit_r12_finite_z_87_104.py`)

| File | Type | $V$ | $E$ | $F$ | $\min\deg$ | Exact 3D HS | Certified Height | 266-bit `mpmath.iv` + 160/300-dps Closed 3D |
| :--- | :--- | ---: | ---: | ---: | ---: | ---: | ---: | :--- |
| [`polyhedron_87v_170f_zerodeg3_r12_finite_z_certified.json`](../examples/champions/polyhedron_87v_170f_zerodeg3_r12_finite_z_certified.json) | **All-Time Smallest Closed 3D** (`28v` + `62v` lens, **245× taller than R8 deg-3**, 1:1 STL) | **87** | 255 | **170** | **4** | **14,280** | **$H_{\text{tot}}/D = 2.505\times 10^{-10}$** | ALL 5 Z3 cases `UNSAT` (`wr=0.7920`) + **95/95** 160-dps + **60/60** 300-dps full 3D |
| [`polyhedron_104v_204f_regtet_zerodeg3_r12_finite_z_certified.json`](../examples/champions/polyhedron_104v_204f_regtet_zerodeg3_r12_finite_z_certified.json) | **All-Time Smallest Regular Tet** ($4\times 28\text{v}$, **2× taller & −8v vs R10**, 1:1 STL) | **104** | 306 | **204** | **4** | **20,604** | **$Z_{\max}/D = 4.899\times 10^{-10}$** | 4× congruent `UNSAT` (`wr=0.5900`, 25.1s) + **60/60** 160-dps + **60/60** 300-dps full 3D |

### Track 3 — Exhaustive `28v` Sharpness & Three Exact Sub-28v Obstruction Theorems

- Proved via four surgical attacks (allowing both `min_int_deg = 4` and `min_int_deg = 3`, Mode B & full Mode C) that no `< 28v` cap exists across **`2,530`** exhaustive 6v acute topologies (`0 / 2,530`, `min_surv = 3`), **`800`** 7v obtuse `91.5°` topologies (`0 / 800`, `min_surv = 5`), **`6`** coupled double-pocket topologies (`25v–27v`, `0` UNSAT), **`2`** coupled 7v hub-fan `H` orientations (`27v`, `0 / 9` UNSAT), and all **`43`** concave-lift-feasible 1-edge contractions of `cap_28v_3rim_zerodeg3.json` (`0 / 43` UNSAT) — establishing **Theorems 1–3** below (see [`figures/r12_altitude_circle_obstruction.svg`](../figures/r12_altitude_circle_obstruction.svg) and [`figures/r12_sub28_campaign_dashboard.svg`](../figures/r12_sub28_campaign_dashboard.svg)).

---

## Key Minimality & Obstruction Theorems

Several sharp structural boundaries emerged from exhaustive search, exact convex LP
diagnostics, and Z3 verification across Rounds 1–12:

1. **Tightness of the 28-Vertex Single Bent-Arm Hub Family (Round 4):**
   - Every pocket tip in `cap_28v_3rim_stacked.json` is load-bearing: deleting any single
     degree-3 pocket vertex makes the cap SAT even under Mode C.
   - Removing the core helper `w_H2` or macro splitter `s_l` (attempting 27v) fails
     geometrically to produce a two-sided hub-fan cone contradiction at `r`. Reaching
     $< 28$ vertices in a strictly convex 3-rim cap therefore requires either a smaller
     force-child gadget than 7 vertices or a new combinatorial obstruction beyond the
     single bent-arm hub.

2. **The Bent-Arm $\rho$-Wall Theorem (Round 5):**
   - In any single bent-arm hub cap (28v stacked or 31v zero-deg-3 NS8), let
     $\rho = \|P_l - P_r\| / D_{\text{rim}}$ be the scale ratio of the bent-arm segment
     $r$–$l$. Exact 28-variable / 31-variable concave-height LP diagnostics reveal two
     directly competing curvature-moment constraints:
     1. The **hub-fan arc condition at $r$** requires the forced macro gadgets
        (`GlA`, `GlB`) to out-torque $l$ in the witness cone at $r$.
     2. The **escape-blocking moments at $l \to C$ and $l \to s_l$** require the macro
        gadgets to dominate $r$'s counter-torque $\kappa_r (C - l) \cdot (l - r)$, which
        scales linearly in $\rho$ relative to the concave fold budget around $r$.
   - Consequently, macroscopic true-scale separation ($\rho \gtrsim 10^{-2}$) is
     *geometrically incompatible* with a single bent-arm hub lift: reducing $\rho$ below
     the $\rho$-wall forces $\log_{10}(d_{\min}/D) \lesssim -12$ (achieved at $-12.37$ by
     the decoupled 31v NS8 cap). Achieving true 1× drawability ($d_{\min}/D > 1/600$)
     with $\min d_{\text{int}} = 4$ and $\theta_{\max} < 170^\circ$ therefore *requires*
     switching to the 57v forced 3-cycle architecture, explaining the sharp two-point
     "One Ring" Pareto frontier.

3. **Multi-Wall `NS_{5k+3}` & `MW_{4k+3}` Force-Child Families (Round 5):**
   - A single-collector NS8 gadget ($k = 1$) forces $\theta_{\max} \ge 165.000^\circ$.
   - Generalizing NS8's single collector $y$ to $k$ wall vertices $(y_1, \dots, y_k)$
     separating $k + 1$ non-stacked pockets yields two infinite zero-deg-3
     ($\min d_{\text{int}} = 4$) pure-`edgeScore` families whose interior wall-angle
     average drops as
     $$\theta_{\text{avg}}(k) = 180^\circ - \frac{30^\circ k}{k + 1} \quad \Big(165.0^\circ,\; 160.0^\circ,\; 157.5^\circ,\; \dots \to 150.0^\circ\Big):$$
     - **`NS_{5k+3}`** on a plain 3-rim triangle ($k=1$: NS8; $k=2$: NS13; $k=3$: NS18),
       assembled around a 3-cycle using a **shared-$R_1$ (`r1_mid`) dual-splitter** layout
       so two gadgets in a sector sit inside a $< 90^\circ$ cone at `r1_mid` and cannot
       bulldoze one another.
     - **`MW_{4k+3}`** on a strictly convex multi-gon rim ($k=3$: MW15), placing all
       $k + 1$ pocket apices directly on the outer convex rim to eliminate the $R_1$
       valley pinch altogether.

4. **The `157.500°` Single-Layer $k$-Wall Lower Bound Theorem (Round 5):**
   - Although the wall-average formula $180^\circ - 30^\circ k / (k+1)$ approaches
     $150.000^\circ$ as $k \to \infty$, any **single-layer** $k$-wall gadget (where
     outer wall vertex $y_0$ connects directly to core vertex $V$ and first pocket apex
     $m_1$) contains the boundary corner triangle $(V, y_0, m_1)$ whose obtuse angle at
     $y_0$ satisfies $\angle(V, y_0, m_1) = 90^\circ + \alpha_0$, locking the overall
     single-layer $k$-wall floor tightly at **`157.500°`** for all $k \ge 3$!
   - Our verified 27-rim $6 \times \text{MW15}$ champion (`120v / 211f`,
     $\theta_{\max} = 157.7628^\circ$) comes within **$0.26^\circ$** of this exact
     single-layer floor, narrowing the gap to the $140.25^\circ$ abstract benchmark
     from $25.2^\circ$ (Round 4) down to $17.5^\circ$. Breaking below $157.500^\circ$
     in a strictly convex cap requires a **multi-layer collector cascade** (inserting
     secondary $q$-collector vertices beneath the outer wall triangles).

5. **Pure `edgeScore` vs. Hub-Fan Trade-Off:**
   - Forced 3-cycle caps (`50v` S7, `51v` / `54v` zero-splitter, `57v` S8/NS8/F8, `93v` NS13, `120v` MW15, `123v` NS18)
     achieve **pure `edgeScore` UNSAT** (Mode A with *zero* vertex-fan witnesses),
     unlocking both 1× zero-zoom drawability ($d_{\min}/D = 1/63.7$) and sub-$158^\circ$
     strictly convex triangle angles ($\theta_{\max} = 157.76^\circ$).
   - Conversely, exploiting a **single hub-fan witness** at `r` eliminates the 3-cycle
     overhead entirely, cutting 3-rim cap size to **28v** (stacked) / **31v** (zero-deg-3)
     and closed 3D polyhedron size via 2-cap lenses to **87v** (stacked) / **97v** (zero-deg-3).

6. **Macroscopic Finite-Height 3D Open Caps (`V ≤ 24`) — Tallness Helps Unfolding & Universal Cracked-Shell Escape (Round 6):**
   - Exhaustive finite-height 3D unfolding analysis across small strictly convex open caps
     with $V \le 24$ shows that moving away from the shallow-cap limit ($s \to 0^+$)
     makes unfolding dramatically *easier*: macroscopic height increases non-overlapping
     unfolding feasibility by **$19\times\text{–}124\times$**.
   - Across all tested finite-height geometries, every surviving unfolding exploits a
     universal **`cut_rim_entries = 1` cracked-shell escape**, where the cut tree enters
     from a single rim vertex and peels the tall cap open like a cracked shell without
     triggering shallow-cap first-order overlap obstructions.

7. **Open-Spiral Maxwell–Cremona Obstructions (Round 6):**
   - Attempting to build strictly convex pocket-free open-spiral / pinwheel counterexamples
     encounters three coupled geometric obstructions governed by the Maxwell–Cremona
     correspondence:
     1. **Direct-Edge Twin-Peak Escape:** Direct triangulation edges joining spiral peaks
        immediately provide a valid escape cut unless mediated by intermediate barrier vertices.
     2. **`BG82` 189/191 Penrose Staircase:** Enforcing cyclic rotational symmetry on
        balanced spiral gradients triggers a 189/191 cyclic-height contradiction
        ("Penrose staircase") in the Maxwell–Cremona reciprocal stress-force diagram.
     3. **Outward Curvature-Amplification Law on Clamshell Open-Spiral Diodes:** Even when
        a pocket-free open-spiral triangulation admits an exact flat-rim strictly concave
        geometric lift — demonstrated explicitly by the 55-vertex 3-Clamshell cap
        [`abstract_cap_55v_4rim_clamshell_spiral.json`](../examples/champions/abstract_cap_55v_4rim_clamshell_spiral.json)
        (`5,408` exact concavity pairs verified) — strict concavity forces Gaussian
        curvature to amplify *outward* along the clamshell diode arms rather than
        concentrating on the inner peaks, blocking strictly convex lifting of the
        abstract peak-weight Mode-B UNSAT certificate.

8. **Blind Small-Blocker Threshold (`k = 4` SAT vs. `k = 5, 6` Abstract Mode-B UNSAT & Maxwell–Cremona Barrier) (Round 6):**
   - Systematic blind search over small $k$-vertex force-child blockers without any
     Barish-pocket prior establishes a sharp combinatorial threshold:
     - **`k = 4` is SAT** (no 4-vertex abstract or convex force-child blocker exists).
     - **`k = 5, 6` achieves abstract Mode-B UNSAT**, yielding **83 distinct blind
       gadgets** and assembling directly into the 100% blind-discovered, zero-Barish-pocket
       42-vertex 3-rim zero-deg-3 cap
       [`abstract_cap_42v_3rim_blind_deg4.json`](../examples/champions/abstract_cap_42v_3rim_blind_deg4.json).
     - **Maxwell–Cremona strict-convex barrier:** Although 83 blind gadgets achieve Mode-B
       UNSAT with abstract weights at $k = 5, 6$, the Maxwell–Cremona equilibrium
       constraints block strictly convex height lifts at $k = 5, 6$, explaining why all
       known strictly convex force-child gadgets still require $\ge 7$ vertices (Barish7 / S7)
       or $\ge 8$ vertices with $\min d_{\text{int}} = 4$ (NS8).

9. **Mode-B Straight-Spoke Lemma & `< 30°` Blocking-Wedge Concavity Ceiling (Round 6):**
   - Dropping $C_3$ rotational symmetry does not remove the fundamental angular bottleneck
     of Mode-B vertex-fan blocking: the **Mode-B Straight-Spoke Lemma** shows that
     blocking both fan arcs across a straight spoke imposes a **`< 30°` blocking-wedge
     concavity ceiling**, sharply constraining how compactly Mode-B blockers can be
     packed into a strictly concave triangulation even in fully asymmetric layouts.

10. **Diagonal-Flipped Multi-Layer $k$-Wall (`MWF_{4k+3}`) & `150.000°` Asymptotic Floor (Round 7):**
    - Starting from the single-layer multi-gon $k$-wall gadget `MW_{4k+3}` (locked at
      $157.500^\circ$ by the boundary corner triangle $(V, y_0, m_1)$), flipping $d$
      bottleneck diagonals $(V, m_j) \to (y_{j-1}, y_j)$ on the left flank and $d$
      symmetric diagonals on the right flank ($2d \le k - 1$) inserts **zero extra
      vertices**, preserves the weight-independent $(k + 1\text{ pockets vs. }k\text{ wall vertices})$
      pigeonhole invariant for all $\kappa > 0$, and completely eliminates the
      $90^\circ + \alpha_0 = 157.500^\circ$ single-layer bottleneck.
    - This unlocks the full wall-average asymptote
      $$\theta_{\max}(\text{MWF}_{4k+3}) \to 180^\circ - \frac{30^\circ k}{k + 1} \xrightarrow{k \to \infty} 150.000^\circ$$
      ($k = 5, d = 1 \to 155.000^\circ$, verified at $155.263^\circ$ in [`r7_cap_180v_39rim_6xmwf23_k5d1_155deg.json`](../examples/history/r7_cap_180v_39rim_6xmwf23_k5d1_155deg.json);
      $k = 7, d = 2 \to 153.750^\circ$, verified at $154.060^\circ$ in [`r7_cap_240v_51rim_6xmwf31_k7d2_154deg.json`](../examples/history/r7_cap_240v_51rim_6xmwf31_k7d2_154deg.json);
      pushed in Round 8 to $k = 15, d = 6 \to 151.875^\circ$, verified at **$151.9502^\circ$** in [`cap_480v_99rim_6xmwf63_k15d6_151deg.json`](../examples/champions/cap_480v_99rim_6xmwf63_k15d6_151deg.json)).

11. **Finite-Height Exact 3D Interval Certification & Blind `k = 7` Dihedral-Coupling Obstruction (Round 7):**
    - **Macroscopic finite-height certification:** Combining the Exact Finite-$s$
      Rotation-Product Identity (Theorem 1), Exact Rotation Linearization Bound (Lemma 1),
      Local Right-Bank Spherical-Holonomy & Gronwall Bound (Lemma 2A), Global BFS-Forest
      Gauss–Bonnet Fixed-Point Contraction $A + C M^* < M^*$ (Lemma 2B), and explicit
      rational 2D triangle-interior overlap certificates in 200-bit outward-rounded
      `mpmath.iv` arithmetic certifies global non-unfoldability directly at finite 3D
      height $Z_{\max}/D = 1/18.78$, proving that Round 6's cracked-shell escape on small
      $V \le 24$ caps does *not* prevent macroscopic, 1:1 3D-printable counterexamples.
    - **Blind `k = 7` (`min_deg = 4`) dihedral-coupling negative result:** Extending Round 6's
      blind small-blocker search to $k = 7$ via systematic 1-vertex interior edge-split
      lifts and topological flips of all top blind $k = 6$ ($\min\deg = 4$) Mode-B gadgets
      confirms that while the $k = 7$, $\min\deg = 3$ control hits $\text{surv} = 0$
      (recovering Barish7-type pockets), every tested $k = 7$, $\min\deg = 4$ strictly
      convex lift is blocked by a **dihedral-coupling obstruction** under Maxwell–Cremona
      concavity even under full Mode B and Mode C — sharpening the minimality frontier for
      zero-deg-3 strictly convex force-child gadgets at $k = 8$ (`NS8`).

12. **Symmetric 2-Rim-Apex Diagonal-Flipped 3-Rim `SNSF_{5k+4}` Family & `154.286°` Closed-3D Floor (Round 8):**
    - On a **plain 3-rim triangle** $[R_1, R_2, V]$ (zero extra rim vertices, enabling
      direct zero-shear $A_4/T_d$ regular-tetrahedron assembly!), placing $k = 2m$ wall
      collectors symmetrically between rim apices $R_2$ (feeding left valleys $y_0,\dots,y_{m-1}$)
      and $R_1$ (feeding right valleys $y_m,\dots,y_{k-1}$) with top boundary triangle
      $(R_1, R_2, T_m)$ and diagonal flip depth $d$ yields the weight-independent,
      zero-deg-3 (`min_int_deg = 4`) force-child family **`SNSF_{5k+4}`**.
    - Its exact analytic angle floor for even $k = 2m$ is
      $$\theta_{\text{floor}}(\text{SNSF}_{5k+4}) = \max\!\left(180^\circ - \frac{30^\circ k}{k+1},\; 180^\circ - \frac{22.5^\circ(k+2)}{k+1}\right),$$
      which balances both constraints simultaneously at $k = 6, d = 1$ (`SNSF34`, 34 interior
      vertices, 69 faces) at **$180^\circ - 180^\circ/7 = 154.2857^\circ$** — achieved within
      $0.27^\circ$ by our verified closed 3D record
      [`r8_polyhedron_868v_1732f_regtet_snsf34_154deg.json`](../examples/history/r8_polyhedron_868v_1732f_regtet_snsf34_154deg.json)
      ($\theta_{\max}^{3\text{D}} = 154.5560^\circ$, 1,498,180 exact 3D half-spaces $< 0$, superseded in Round 9 by 2-tier `SNSF-Q86` at $151.8485^\circ$).

13. **The `150.000°` Thales Disk + Polygon Angle-Sum Theorem & Maxwell Needle Escape Obstruction (Round 8):**
    - **Thales Disk + Polygon Angle-Sum Theorem (`150.000°` Barrier):** In any pure-`edgeScore`
      force-child gadget whose blocking pockets enforce strictly negative inner products
      $(P_y - P_x) \cdot (P_x - P_z) < 0$ (confining each blocking vertex inside the open
      Thales disk on diameter $P_x P_y$), combining the Thales-disk obtuse-angle lower bound
      with the planar polygon interior angle-sum identity proves that pushing all wall and
      pocket triangles simultaneously below **`150.000°`** is impossible in the multi-wall
      force-child class. Our 480-vertex / 99-rim $6 \times \text{MWF63}$ champion
      ([`cap_480v_99rim_6xmwf63_k15d6_151deg.json`](../examples/champions/cap_480v_99rim_6xmwf63_k15d6_151deg.json),
      $\theta_{\max} = 151.9502^\circ$) sits within **$1.95^\circ$** of this exact theoretical floor.
    - **Maxwell Needle Escape Obstruction (`abstract_cap_63v_9rim_140deg.json`):** Although
      Round 2's 63-vertex 9-rim abstract benchmark achieves $\theta_{\max} = 140.25^\circ$
      with abstract curvature weights $\kappa_z > 0$, attempting to realize its sub-$150^\circ$
      triangulation with a strictly convex height lift $Z$ hits the **Maxwell Needle Escape
      Obstruction**: Maxwell–Cremona reciprocal equilibrium forces curvature to leak out of
      the acute/sub-$150^\circ$ needles into adjacent ridge edges, opening a valid escape cut
      that breaks UNSAT whenever $\kappa = \kappa(Z)$.

14. **Exact Reference Unfolding $U_0$, Zero-Winding Local Holonomy, & the `97v` Physical Unfolding Ceiling (`s = 1/1000` vs. `1/750`) (Round 8):**
    - Replacing Euclidean projection coordinates in [`verify/verify_r8_finite_z.py`](../verify/verify_r8_finite_z.py)
      with a per-edge/per-fan heavy-leaf **Exact Reference Unfolding $U_0$**, combined with
      the **Zero-Winding Local Holonomy Theorem** ($n_w = 0$ along the entire right bank
      in both 1-piece and 2-piece cut forests), **Fan-Fixed-Point Cancellation**, and the
      **Exact Telescoping Finite-Angle Pivot** $\Phi(0) = \sum_i R(\sum_{j<i} K_j)(I - R(K_i)) c_i$,
      eliminates all $1 - \cos(\phi_g)$ foreshortening, spherical excess $|\omega_0(g)|$,
      and $K_i^2$ self-curvature error. This doubles macroscopic certified height to
      **$Z_{\max}/D = 1/9.10$** (`220v` regular tet, `d_min/D = 1/546.7`) and certifies
      ALL 5 exact Z3 cases on both the **`97v` zero-deg-3 lens** ($H_{\text{total}}/D = 1/17,751$,
      $s_{\text{top}} = 1/1000$) and the **`87v` smallest lens** ($H_{\text{total}}/D = 1.024 \times 10^{-12}$).
    - **Exact Physical Unfolding Ceiling of the `97v` Lens:** Independent 65-dps exact 3D
      unfolding diagnostics on the 31v top cap $C_+$ of the 97v lens show that while
      **$s_{\text{top}} = 1/1000$** ($Z_{\text{top}}/D = 1/19,526$) is rigorously certified
      UNSAT in 216-bit `mpmath.iv`, raising the height scale slightly to **$s_{\text{top}} = 1/750$**
      ($Z_{\text{top}}/D = 1/14,644$) admits an actual non-overlapping 3D unfolding with zero
      physical face intersections — proving that our Round 8 certificate sits within
      **$1.33\times$** of the exact physical unfolding ceiling!

15. **Anti-Wrapping Adaptive Edge-Crossing Lemma (`certify_onering_iv.py`) (Round 8):**
    - On low-obtuseness triangles ($\theta_{\max} < 170^\circ$ down to $164.59^\circ$),
      fixed rational barycentric overlap points suffer angular wrapping looseness at finite
      height. Choosing an **adaptive edge-crossing witness** $t_0(S_x) = c \cdot \delta_\perp(S_x) / L_{xp}$
      paired with per-vertex linearized Lemma 1+2 bounds in 200-bit outward-rounded `mpmath.iv`
      eliminates wrapping artifacts cleanly — certifying the first **sub-$165^\circ$ finite-height
      closed 3D counterexample** ([`polyhedron_flagship2_93v_364v_sub165_certified.json`](../examples/champions/polyhedron_flagship2_93v_364v_sub165_certified.json),
      $364\text{v} / 724\text{f}, \min\deg = 4, \theta_{\max}^{3\text{D}} = 164.5905^\circ, Z_{\max}/D = 1/51.70$)
      alongside 1× printable `220v` One Ring flagships at $169.38^\circ$ ($Z/D = 1/29.86, d/D = 1/660$)
      and $167.84^\circ$ ($Z/D = 1/48.93$).

16. **Mirrored-`NS8` Zero-`w_H2` Hub & Two-Subcap Necessity Theorem (Round 9):**
    - **Mirrored-`NS8` Zero-`w_H2` Hub (`30v / 94v / 112v`):** In Round 5's `31v` zero-deg-3 bent-arm cap, helper vertex `w_H2` was needed to insulate the core pocket `H` from the macro edge `(r, B)`. Reflecting `NS8` (`NS8_FACES_M`) and embedding it directly inside the CW triangle `(B, l, r)` eliminates `w_H2` completely while keeping $\min d_{\text{int}} = 4$ everywhere — cutting the zero-deg-3 3-rim cap to **30v / 55f** ([`r9_cap_30v_3rim_zerodeg3.json`](../examples/history/r9_cap_30v_3rim_zerodeg3.json), further cut to `28v` in Round 11 via Universal `NS7`), the asymmetric 2-cap lens to **94v / 184f** ([`r9_polyhedron_94v_184f_zerodeg3.json`](../examples/history/r9_polyhedron_94v_184f_zerodeg3.json), upgraded to 266-bit finite-height certification in Round 10's [`r10_polyhedron_94v_184f_zerodeg3_r10_finite_z_certified.json`](../examples/history/r10_polyhedron_94v_184f_zerodeg3_r10_finite_z_certified.json) and superseded by Round 12's `87v`), and the $T_d$-symmetric true regular tetrahedron to **112v / 220f** ([`r9_polyhedron_112v_220f_regtet_zerodeg3.json`](../examples/history/r9_polyhedron_112v_220f_regtet_zerodeg3.json), upgraded to 266-bit finite-height certification in Round 10's [`r10_polyhedron_112v_220f_regtet_zerodeg3_r10_finite_z_certified.json`](../examples/history/r10_polyhedron_112v_220f_regtet_zerodeg3_r10_finite_z_certified.json) and superseded by Round 12's `104v`).
    - **Two-Subcap Necessity Theorem (Lens Minimality):** In any 2-cap lens assembly $C_+ \cup C_-$ over a 3-rim equator $(A, B, C)$, killing all three 2-piece rim-edge splits $(AB, BC, CA)$ of $C_-$ requires at least **two** full 1-piece-UNSAT sub-caps $(K_1, K_2)$ inside $C_-$ in addition to the top cap $C_+$ and a third sector blocker $T_3$ (one sub-cap alone always leaves an unblocked 2-piece split passing through the complement). Consequently, any 2-cap lens built from a $V_{\text{cap}}$-vertex minimal cap obeys the sharp scaling $V_{\text{lens}} \approx 3 V_{\text{cap}} + 4$ (achieved at $28 \to 87\text{v}$ and $30 \to 94\text{v}$).

17. **Finite-Height Angular Budget Law ($G < A - K_3 - 120^\circ$) & Correlated Base-Edge Crossing Lemma (Round 9):**
    - **Finite-Height Angular Budget Law:** On a macroscopic finite-height $C_3$-symmetric 57v cap with core vertex defect $K_3 > 0$, interior core-cycle angle $A = \angle_{3\text{D}}(v_4, v_3, r_0)$, wing offset $B$, and gadget angular width $G$, exact 3D unfolding overlap across the core-cycle edge $(4 \to 3)$ requires $A + B > 210^\circ$, while exact overlap along the rim-exit edge $(3 \to 0)$ with finite-angle cotangent weight $w_9 = dx_9 + dp_9 \cot(K_3) > 0$ requires $B + G < 90^\circ - K_3$. Combining both inequalities gives the exact finite-height geometric budget
      $$G < A - K_3 - 120^\circ.$$
      As $Z_{\max}/D$ rises, $K_3$ grows and eats directly into the allowed gadget width $G$ — simultaneously explaining why macroscopic domes push $\theta_{\min}$ down at extreme height ($1/5.27$) and enabling **conformal/isometric 3D wing counter-rotation** that pushes certified height all the way to **$Z_{\max}/D = 1/5.27$** (**$2.0035\times$** flat tet volume, $\Theta_{\text{cap}} = 31.73^\circ$) and creates the hand-holdable champion at **$Z_{\max}/D = 1/8.33, d_{\min}/D = 1/293.4, \theta_{\min} = 1.065^\circ$**!
    - **Correlated Base-Edge Crossing Lemma ([`verify/verify_r9_physical.py`](../verify/verify_r9_physical.py)):** Coupling exact reference unfolding $U_0$ with correlated base-edge crossing bounds and extended uncut-path face-overlap checks in 216-bit outward-rounded `mpmath.iv` eliminates conservative worst-case summation looseness across sibling subtrees, enabling single-iteration (`1 iter`) 216-bit `mpmath.iv` certification of all three Round 9 physical-3D champions (`1/5.27`, `1/8.33`, and pure edge-only `0`-fan `1/13.52`).

18. **2-Tier Multi-Apex `SNSF-Q_{5k+6}` Family — Breaking Round 8's `154.286°` Closed-3D Ceiling Down to `151.848°` (Round 9):**
    - Round 8's 1-tier `SNSF_{5k+4}` was locked at $154.286^\circ$ because all left-half wall peaks connected directly to $R_2$. Adding horizontal edges $(T_j, T_{j+1})$ breaks the pigeonhole trap via cross-valley bypasses.
    - **`SNSF-Q_{5k+6}`** preserves **zero** horizontal edges $(T_j, T_{j+1})$ and inserts two interior 2nd-tier collector apices $(Q_L, Q_R)$ inside the plain equilateral 3-rim triangle $[R_1, R_2, V]$ ($R_2$ at $\gamma_{\text{out}} = 33^\circ$ collects outer valleys $0,\dots,n_s-1$; $Q_L$ at $\gamma_{\text{in}} = 14^\circ$ collects inner valleys $n_s,\dots,m-1$, symmetrically $Q_R, R_1$), paired with an asymmetric outer chevron ($D_{\text{out},R_1} = 7400 > D_{\text{out},R_2} = 5200$).
    - Every non-pocket triangle stays $< 147^\circ$ for **all** even $k$, unlocking the full $180^\circ - \frac{30^\circ k}{k+1} \to 150.000^\circ$ floor directly on a zero-shear $T_d$-symmetric closed 3D regular tetrahedron — reaching **$\theta_{\max}^{3\text{D}} = 151.8485^\circ$** ($\theta_{\max}^{\text{flat}} = 151.8474^\circ$) on [`polyhedron_2116v_4228f_regtet_snsfq86_k16d6_151deg.json`](../examples/champions/polyhedron_2116v_4228f_regtet_snsfq86_k16d6_151deg.json) (`2,116v / 4,228f`, **8,933,764** exact 3D half-spaces $< 0$), surpassing even Round 8's 99-rim open cap record (`151.9502°`)!

19. **Exact 3D Finite-Curvature Pocket-Wall Theorem (Escape Hatch 1 Obstruction, Round 9):**
    - On **any** strictly convex 3D polyhedral surface at arbitrary finite positive angle defects $K_a, K_b, K_m > 0$, exact 3D unfolding overlap of a weight-independent 3-vertex pocket $(A, L, R, a, b, m)$ requires $\phi_L < 90^\circ + K_m/2$ and $\phi_R + K_b < 90^\circ - K_m/2$. Summing cancels $\pm K_m/2$ identically and gives
      $$\angle_{3\text{D}}(a, m, b) > 180^\circ - \angle_{3\text{D}}(a, A, b) + K_b.$$
    - Together with 3D Gauss–Bonnet along any $k$-valley wall, this proves that macroscopic 3D positive curvature **strictly raises** the pocket-wall angle floor above $150.000^\circ$ (ruling out finite-$Z$ angle shrinkage as an escape hatch below $150^\circ$).

20. **Anti-Delaunay Stokes Curvature-Amplification Theorem (Escape Hatch 2 Obstruction, Round 9):**
    - Any `< 90°` blocking barrier edge $(u, v)$ satisfies $\angle u m v + \angle u t v > 180^\circ$ (strictly **anti-Delaunay**), forcing an outward radial slope amplification factor $\lambda = |\nabla Z_{\text{ext}}| / |\nabla Z_{\text{int}}| > 1$ across the wall $\Gamma$ in any strictly concave height lift $Z$.
    - Applying Stokes'/Green's theorem to $\kappa_v = \mathrm{Area}(\partial Z(v))$ in the gradient plane yields, **independently of gradual cascade shells ($L = 1, 2, 3$) or multi-spike rings ($r = 3, 4$)**:
      $$\frac{\sum_{c \in \text{core}} \kappa_c}{\sum_{w \in \text{wall}} \kappa_w} \le \frac{1}{\lambda^2 - 1} < 1.$$
    - Quantitatively, single walls cap at $\le 0.360\times$, $L=1$ cascade at $0.380\times$, 3-/4-spike rings at $0.254\times / 0.241\times$, `SYM20` (`140.25°`) at $\le 5.10 \times 10^{-4}\times$ ($\kappa_{\text{wall}}/\kappa_m \ge 1,960\times$), and `GRID17` (`113.31°`) at $\le 2.35 \times 10^{-7}\times$, vs. $> 2,000\times$ required by Z3 Force-Child — a **6–10 order-of-magnitude impossibility gap** corroborated by `0 / 63` Mode A + multi-child Mode B Z3 UNSAT hits across clean `< 150°` strictly concave $C_3$–$C_6$ twisted domes.

21. **`3 → 0` Shielding Obstruction (`60v` Inner-Ring Dome) & Theorem 4 Euler-Tour Subtree Unfolding (`HEX6 111v`) (Round 10):**
    - **`3 → 0` Shielding Obstruction (Leaf-Hub Principle):** Replacing the flat central triangle $(3, 4, 5)$ of the 57v NS8 cap with an elevated, unguarded inner dome — either a single apex (`58v`) or a $C_3$-symmetric inner ring (`60v`, $\min\deg = 4$) — fails to break the finite-height ceiling because unguarded high-curvature inner vertices act as *curvature shields* rather than force-child blockers: cut paths route directly from core hub $3$ through the unguarded inner vertices out to the rim ($3 \to \text{inner} \to 0$) without triggering edge or fan overlap.
    - **Theorem 4 (Euler-Tour Subtree Unfolding) on `HEX6 111v`:** Guarding all 6 hubs with conformal NS8 pairs yields the zero-deg-3 hexagonal super-dome `HEX6 111v` (`436v / 868f` regular tet, reaching $Z/D = 0.220, \text{Vol} = 2.432\times$). Certifying multi-hub macro subtrees requires **Theorem 4 (Euler-Tour Subtree Unfolding)** — unfolding along the exact Euler tour of the macro subtree $T_x$ while bounding unpinned minor vertices via recursive spherical-holonomy Gronwall radii $d \leftarrow d + 2\sin(K_g/2)(r_{\max} + d + R_{\text{univ}})$. Diagnostics show that balanced 6-hub curvature still hits multi-hub/wing escapes past the angular budget, whereas direct 3D-transport optimization on `57v NS8` breaks past Round 9's `0.18980` ceiling to **$Z_{\max}/D = 0.19500 = 1/5.13$** ([`r10_polyhedron_220v_436f_ns8_r10_tall_superdome_certified.json`](../examples/history/r10_polyhedron_220v_436f_ns8_r10_tall_superdome_certified.json), $2.0023\times$ flat tet volume, $\Theta_{\text{cap}} = 31.66^\circ$, verified in [`verify/verify_r10_superdome.py`](../verify/verify_r10_superdome.py), and pushed past $1/5$ to `0.20475` in Round 11).

22. **Quadratic Coupling Law for Tactile Dihedral Bend Angles $\delta_{\min}$ (Round 10):**
    - On physical-3D 57v NS8 caps ($Z_{\max}/D = 1/8.33$), the flattest interior dihedral crease $\delta_{\min}$ is controlled quadratically by the perpendicular widths of the 4 internal NS8 diamonds and couples inversely to the curvature dynamic range $\kappa_{\text{ratio}} = K_{\max}/K_{\min}$.
    - Optimizing all 4 diamonds simultaneously with perpendicular inflation moves and an iteratively-reweighted exact finite-slope 3D dihedral LP lifts **$\delta_{\min}$ by $55.3\times$** over Round 9 (from $2.76 \times 10^{-5\circ}$ to **$1.5262 \times 10^{-3\circ}$**) while crushing **$\kappa_{\text{ratio}}$ by $65.2\times$** (from $10^{8.88}$ down to **$10^{7.07}$**) in [`r10_polyhedron_220v_436f_ns8_r10_tactile_dihedral_certified.json`](../examples/history/r10_polyhedron_220v_436f_ns8_r10_tactile_dihedral_certified.json) (pushed to $101.5\times$ / $2.802 \times 10^{-3\circ}$ in Round 11), and delivers a zero-fan, $\theta_{\min} > 1^\circ$ companion ([`polyhedron_220v_436f_ns8_r10_tactile_fat1x_certified.json`](../examples/champions/polyhedron_220v_436f_ns8_r10_tactile_fat1x_certified.json), $\delta_{\min} = 5.359 \times 10^{-4\circ} = 19.4\times$ R9, $d_{\min}/D = 1/312.8$, $\theta_{3\text{D}} \in [1.046^\circ, 174.64^\circ]$, **0 fan clauses**).

23. **3D Spherical-Gauss-Map Anti-Delaunay Obstruction Theorem & Macroscopic Disjoint-Collision Anatomy (Round 10):**
    - **3D Spherical-Gauss-Map Anti-Delaunay Obstruction Theorem:** While finite 3D height lets the Gauss-sphere solid angle $\Omega(r) = 2\pi(1 - 1/\sqrt{1+r^2})$ break Round 9's planar Stokes ceiling $1/(\lambda^2-1)$ on steep cones (reaching $K_m / K_{\text{ring}} = 37.95\times$ on a $C_6$ horizontal mesa-cliff with $\theta_{\max}^{3\text{D}} = 89.93^\circ$), preserving **any** 3D acute blocking turn $\angle_{3\text{D}}(A, a, m) < 90^\circ$ with outward slope amplification $\lambda = s_{\text{out}}/s_{\text{in}} > 1$ forces $s_{\text{in}} \cdot s_{\text{out}} < \cos\angle_{xy}(A, a, m) < 1 \implies s_{\text{in}} < 1/\sqrt{\lambda}$. Evaluating $\Omega$ at this strict upper bound seals equatorial compression with the exact 3D spherical ceiling
      $$\frac{K_{\text{core}}}{K_{\text{wall}}} < \frac{\Omega(1/\sqrt{\lambda})}{\Omega(\sqrt{\lambda}) - \Omega(1/\sqrt{\lambda})} = \frac{1}{(\sqrt{\lambda} - 1)(\sqrt{\lambda + 1} + \sqrt{\lambda})}.$$
      On `SYM20` ($140.25^\circ, \lambda \approx 45$), both critical exit turns hit $90.00^\circ$ and die at $s = 1.0$ ($K_m / \max K_{\text{wall}} = 3.38 \times 10^{-3}$, **5.7 orders of magnitude** below the $> 2{,}000\times$ Z3 threshold; theoretical 3D ceiling $1.30 \times 10^{-2}$, a 5.2-order gap).
    - **Macroscopic 3D Disjoint-Collision Ceiling (`ONLY-disjoint ≤ 0.25%`):** Surveying **293** strictly convex $< 150^\circ$ macroscopic 3D caps and closed polyhedra (plus C++17 CEGAR minimax optimization) shows that although total non-adjacent ($f_1 \cap f_2 = \emptyset$) overlaps climb to `10.1%` on tall caps and `28.8%–65.6%` on extreme lenses/spindles, **`> 99.6%` occur solely on meandering trees that already violate local Mode A/B** (`ONLY-disjoint ≤ 0.25%` everywhere, `0 / 293` un-unfoldable; radial/steepest-edge blooming escapes every shape).

24. **General Mode B Dichotomy & 4-Line Directional Monotone Unfolding Theorem for Acute Caps (Round 10):**
    - **Exact General Mode B Dichotomy ($s \to 0^+$):** For **every** vertex $v$ (both interior $v \in I$ **and** convex rim $v \in R$, closing the rim-vertex audit gap), every non-adjacent face pair $(f_1, f_2)$ incident to $v$, and every intervening cut-arc subtree union $S_A$ with moment $d = \sum_{z \in S_A} \kappa_z(z - v)$, every strict Mode B overlap ($J(d) \in \operatorname{int}(C_1 - C_2)$) satisfies at least one of:
      1. **Case 1 (Backward-Curl — the ONLY case possible at any convex rim vertex $v \in R$):** $d \cdot (u - v) < 0$ for every child ray $u \in A$ (impossible for any leaf child; requires $> 90^\circ$ backward curl behind $v$), OR
      2. **Case 2 (Parent-Pinch — interior $v \in I$ only):** $d \cdot (\operatorname{par}(v) - v) > 0 \iff W(v, \operatorname{par}(v); S_A) < 0$ (strictly subsumed by Mode A on $(v \to \operatorname{par}(v))$!).
      Verified with **`0 / 100,000`** random-fan violations, **`0 / 106`** $< 149.5^\circ$ Z3 caps UNSAT (`0` Int-B, `0` Rim-B), and **`4 / 4`** free-form SA optima SAT.
    - **4-Line Acute-Cap Theorem ($\theta_{\max} < 90^\circ$ at $s \to 0^+$):** Fixing any $u \in S^1$ and setting $\operatorname{par}(x) = \arg\max_{y \in N(x)} \frac{(y-x)\cdot u}{|y-x|}$ confines every tree edge and ancestor-descendant vector to $[-\theta_{\max}/2, +\theta_{\max}/2]$, so $|\angle(p-x, x-z)| \le \theta_{\max} < 90^\circ$ everywhere — simultaneously ruling out **ALL** Mode A, Interior Mode B, and Rim Mode B overlaps for arbitrary positive weights $\kappa_v > 0$.

25. **3-Cycle `C_-` 2-Piece Escape & `s3` Necessity in the `94v` Zero-Deg-3 Lens (Round 10):**
    - **3-Cycle `C_-` Escape:** Testing forced 3-cycle caps (`54v` zero-splitter, `57v` NS8/F8) as candidate smaller 2-piece-immune bottom caps $C_-$ via exact 2-piece Z3 proves they **always fail 2-piece rim-edge splits** across Modes A, B, and C: an interior rim-to-rim path $\gamma$ (e.g., $\gamma = [1, 30, 35, 36, 37, 31, 33, 32, 34, 4, 3, 16, 6, 0]$ on `54v`) slices straight through the 3-cycle core $(3, 4, 5)$, breaking the cycle and letting vertex $5$ escape cleanly to rim vertex $C$.
    - **`s3` Necessity (`94v` Tightness):** Attempting to reach `93v` ($\min\deg = 4$) by deleting the splitter vertex `s3` from sector blocker $T_3$ fails because embedding an 8v NS8 directly inside $(C, A, r_{\text{bot}})$ without `s3` cannot simultaneously preserve strict concavity, $\min\deg = 4$, and blocking across all four cut classes (`1p`, `AB`, `BC`, `CA`) — confirming `s3` is load-bearing and reinforcing `94v` (now 266-bit finite-Z certified alongside `112v` RegTet in [`verify/audit_r10_noncap_small_v.py`](../verify/audit_r10_noncap_small_v.py)) as the sharp zero-deg-3 lens frontier.

26. **The Random-Tree Illusion on Direct Non-Cap 3D Hulls (Round 10):**
    - Direct C++17 adversarial search over non-cap $A_4$-symmetric ($V = 4 + 12k \in [16, 76]$) and buckled-$C_3$ closed 3D polyhedra uncovered geometries (notably at $V = 52$ and $V = 76$) where **`0 / 10,000`** uniform random Wilson spanning trees unfold without overlap — yet deterministic **Steepest-Edge (`2.35%–19.25%`)** and **Greedy Conflict-Free Dual-Tree DFS (`60.35%–72.55%`)** still find abundant non-overlapping unfoldings!
    - This **Random-Tree Illusion** demonstrates that vanishing random-tree survival on general 3D polyhedra is *never* sufficient evidence of non-unfoldability: rigorous global certification (e.g., exact Z3 CEGAR or outward-rounded `mpmath.iv` proofs) is essential.

27. **`HEX6` Even-Polygon 2-Hub Shielding Obstruction & Breaking the `Z_max/D > 1/5` Barrier (Round 11):**
    - **`HEX6` Even-Polygon 2-Hub Shielding Obstruction:** On even-sided multi-hub dome cores (such as the hexagonal 6-hub `HEX6`), pairing adjacent hubs into alternating 2-hub shielding pairs creates non-overlapping multi-hub escape forests that evade single-hub force-child blocking even when every individual gadget is armed at $0$ misses.
    - **Breaking $Z_{\max}/D > 1/5$ on `57v NS8`:** Returning to the 3-hub odd-cycle `57v NS8` core with full 3D-transport wing/core co-optimization breaks cleanly past the $1/5$ threshold to **$Z_{\max}/D = 0.20475 = 1/4.884$**, **$\text{Vol} = 2.0181\times$** flat regular tet, **$\Theta_{\text{cap}} = 32.43^\circ$**, $d_{\min}/D = 1/1312.6$, $\min\deg = 4$, certified in 216-bit (`65-dps`) outward-rounded `mpmath.iv` + 60/60 80-dps exact 3D nets ([`r11_polyhedron_220v_436f_ns8_r11_superdome_zm2048_certified.json`](../examples/history/r11_polyhedron_220v_436f_ns8_r11_superdome_zm2048_certified.json), [`verify/verify_r11_superdome.py`](../verify/verify_r11_superdome.py), surpassed in Round 12 by `196v` at `1/4.237`).

28. **Universal `NS7` (`7v`, $\min\deg = 4$), Homotopy Wide `NS8`, Complete Elimination of the Degree-3 Penalty (`28v / 87v / 104v`), & Single-Hub Dual-Tree Tightness (Round 11):**
    - **Universal `NS7` (`7v`, $\min\deg = 4$) Force-Child Gadget:** Breaking the long-standing `8v` (`NS8`) floor for zero-deg-3 force-child gadgets in every acute triangle ($\theta < 90^\circ$), **Universal `NS7`** uses a central degree-7 hub `d` flanked by two 3-vertex chord-midpoint pockets whose inner vertex `p_Vd` lies strictly inside BOTH Thales diameter circles — achieving pure Mode-A UNSAT with only 7 interior vertices and $\min\deg = 4$!
    - **Homotopy Wide `NS8` & Zero-Deg-3 Parity (`28v / 87v / 104v`):** Pairing Universal `NS7` (for `GlA`) with C++ homotopy continuation of **Wide `NS8`** (for `GlB`, maintaining 0 surviving forests across $1.0 \le |R_1|/|R_0| \le 8.6$ at $\angle = 102.5^\circ$ so vertex `v_3` directly replaces macro splitter `s_l`!) and the zero-`w_H2` mirrored `NS8` core `H` eliminates the degree-3 stacking penalty **completely** across all three vertex-count records: **`28v / 51f` cap** ([`cap_28v_3rim_zerodeg3.json`](../examples/champions/cap_28v_3rim_zerodeg3.json)), **`87v / 170f` closed lens** ([`r11_polyhedron_87v_170f_zerodeg3.json`](../examples/history/r11_polyhedron_87v_170f_zerodeg3.json), upgraded to 266-bit finite-Z certification in Round 12), and **`104v / 204f` regular tetrahedron** ([`r11_polyhedron_104v_204f_regtet_zerodeg3.json`](../examples/history/r11_polyhedron_104v_204f_regtet_zerodeg3.json), upgraded to 266-bit finite-Z certification in Round 12), all independently audited zero-float64 + 60/60 300-dps closed 3D nets in [`verify/audit_r11_coupled.py`](../verify/audit_r11_coupled.py).
    - **Three Coupled-Gadget & Single-Hub Obstructions:**
      1. *Coupled `12v` Shared-Pocket (`25v`) & `14v` Spine-Fusion (`27v`):* Isolated `15v GlAB_shared` is pure Mode-A UNSAT across all 9 geometries tested, yet embedding it in `25v/27v` fails via two-way `l`-bulldozing (`l -> dA -> ... -> v3`) due to $\kappa(d_A)$ coupling across $(v_3, l)$.
      2. *Single-Hub Dual-Tree Angular Budget (`87v` Tight for `28v`):* Sub-cap $K_1$ requires $\gamma_{AB} < 90^\circ$ and $K_2$ requires $\gamma_{BC} \le 101.5^\circ$, forcing $\gamma_{CA} = 360^\circ - \gamma_{AB} - \gamma_{BC} \ge 168.5^\circ > 90^\circ$, which strictly requires an 8v wide-angle blocker (`s3 + NS7` or `NS8`) — proving `87v` is the exact floor for single-hub Dual-Tree lenses built from `28v` caps!
      3. *2-Hub & Symmetric `(2+2)`-Split Probes (`44v/45v -> 85v/87v`):* Both `45v` symmetric `(2+2)` (`K1 + T2 + T3`) and `45v` 2-hub `5xNS8` are SAT on 1-piece forests, confirming that beating `87v` requires either a `< 28v` cap or a genuinely non-single-hub 2-piece core.

29. **Inside-Out ($K_{\text{outer}} \gg K_{\text{inner}}$) Sealing Theorems A1 & A2 (Round 11):**
    - **Theorem A1 (Complete Subsumption of Rim Mode B & Single-Child Case 1 Interior Mode B by Mode A):** From the exact algebraic identity $W(u, v; S_u) = d_u \cdot (u - v) - K(S_u)\|u - v\|^2$, **every** single-child Case 1 ($\beta$-pinch) Interior Mode B overlap and **every** Rim Mode B overlap (single- or multi-child!) on any convex-rim cap (for any $\theta_{\max} < 180^\circ$ and any $\kappa_v > 0$) strictly triggers Mode A on a child edge $(u_i \to r)$ (`0 / 200,000` random-fan violations).
    - **Theorem A2 (Direct-Rim-Exit Neutralization & Outer-Counterweight Dilemma):** Placing high curvature on the rim-adjacent outer ring $W$ hits an inescapable fork: (i) setting $\operatorname{par}(w) = r_w \in R$ makes $\kappa_w(r_w - w)\cdot(w - w) \equiv 0$, completely neutralizing $\kappa_W$; (ii) routing a single high-$\kappa$ $w^* \in W$ inward acts as an overwhelming counterweight rescuing the low-$\kappa$ inner core; and (iii) buffering $W$ from $R$ by a low-$\kappa$ skirt $B$ puts $W$ inside $B$ and re-invokes Round 9's Anti-Delaunay Stokes bound $\sum_W \kappa / \sum_B \kappa \le 1/(\lambda^2 - 1) < 1$, breaking strict concavity! Across 17 structured mesas/spirals ($K_{\text{out}}/K_{\text{in}}$ up to $1.1\times 10^8$), 15 `< 148°` C++17 free-topology SA runs, and 3 deep 60-round Z3-CEGAR runs: **`0 / 35` `< 148°` caps reached UNSAT** (`0` IntB, `0` RimB).

30. **Short-Range 3D Dual-Distance Hierarchy B1 & Swing-Door Cantilever-Detachment Obstruction B2 (Round 11):**
    - **Theorem B1 (Exact Dual-Distance Hierarchy for Strictly Convex 3D Pure Disjoint Collisions):** On a strictly convex 3D polyhedron, `dual_dist = 2` vertex-disjoint collisions are **strictly impossible** ($|f_0 \cap f_2| \ge 1$ always); `dual_dist = 3` obeys $\gamma_0 + \beta_2 + \beta_3 > 360^\circ + \alpha_1 \implies \theta_{\max}^{3\text{D}} > 120^\circ$ algebraically and hits a strictly convex 3D floor of **`146.547°`** (only `4 / 426,844 = 0.0009%` hits across 30,000 random convex hulls); `dist = 4` drops to `138.929°` and `dist = 5` to `131.798°`. An engineered 12v/16f/6-rim **Single Pure Swing-Door Champion** (`144/144` exact Fraction half-spaces `> 0`) achieves **`128.276°`** (`80-dps` pure `ONLY-disjoint` penetration `0.4279`, `ONLY-disjoint = 0.40%`).
    - **Obstruction B2 (Cantilever-Detachment / Convex-Sweep Obstruction):** Because any `< 145°` pure disjoint collision requires an uncut rigid cantilever chain of $d \ge 4$ faces around a high-curvature hinge $v$ ($K_v > 0$), cutting any single hinge edge opens the petals apart by $+K_v > 0$: **`17 / 22` (`77.3%`)** of valid 1-edge reroutes completely disarm the `128.276°` Swing-Door Champion (`0` overlaps at 80 dps), and across **13** adversarial C++17 3D CEGAR runs (`all` & `disj-only` modes, open caps & closed hulls $\le 148^\circ$), **`0 / 13` reached UNSAT**, leaving `42.3%–80.7%` random tree survival and `ONLY-disjoint ≤ 0.25%`.

31. **Tactile Dihedral `101.5×` Lift, Lowest-$\kappa$ Pure-Edge (`10^6.185`), & First Macroscopic `54v` Zero-Splitter `208v` Tetrahedron (Round 11):**
    - Free-36 / surgical dihedral-bend optimization breaks the `2.80e-3°` barrier (**`δ_min = 2.8020e-3° = 101.5×` R9, `1.84×` R10**, **0 fan clauses**, $\kappa_{\text{ratio}} = 10^{6.361}$, $Z/D = 1/11.11$ in [`polyhedron_220v_436f_r11_ns8_tactile_zm09_certified.json`](../examples/champions/polyhedron_220v_436f_r11_ns8_tactile_zm09_certified.json)), establishes the all-time lowest finite-Z curvature dynamic range **`κ_ratio = 10^6.185`** with 100% pure-edge certification (`0 ext / 0 fan`, [`polyhedron_220v_436f_r11_ns8_lowkappa_zm05_certified.json`](../examples/champions/polyhedron_220v_436f_r11_ns8_lowkappa_zm05_certified.json)), lifts `F8` pure-edge tactile bend by **`5.94×`** while cutting $\kappa_{\text{ratio}}$ by **`192×`** ([`polyhedron_220v_436f_r11_f8_tactile_zm035_certified.json`](../examples/champions/polyhedron_220v_436f_r11_f8_tactile_zm035_certified.json)), and upgrades Round 6's `54v` zero-splitter NS8 cap into the **first macroscopic finite-height `208v / 412f` regular tetrahedron** ($Z_{\max}/D = 1/12.50$, $1.485\times$ vol, 84,460 exact half-spaces, **0 fans**, [`polyhedron_208v_412f_r11_54v_nosplitter_zm08_certified.json`](../examples/champions/polyhedron_208v_412f_r11_54v_nosplitter_zm08_certified.json), verified standalone in [`verify/verify_r11_tactile.py`](../verify/verify_r11_tactile.py)).

32. **Rim-Subtension & Convex-Core Dichotomy Theorem & First Sub-200v (`196v / 388f`, `51v NS7`) Macroscopic Super-Dome (`Z_max/D = 0.23600 = 1/4.237`, `Vol = 2.1742×`, `Θ_cap = 41.02°`, `0` Fans!) (Round 12):**
    - **Rim-Subtension & Convex-Core Dichotomy Theorem ([`verify/verify_pent5_dichotomy.py`](../verify/verify_pent5_dichotomy.py), [`figures/r12_pent5_rim_subtension_dichotomy.svg`](../figures/r12_pent5_rim_subtension_dichotomy.svg)):** Why did `HEX6` (6 hubs) and `PENT5` (5 hubs) fail to lift on a 3-rim regular tetrahedron face? Exhaustive collar-triangulation & exact $S^1$ wing-cone verification proves a sharp angular dichotomy controlled by the rim-edge subtension angle $360^\circ / R$:
      1. **3-Rim Equilateral Triangle ($120^\circ > 90^\circ$) & 4-Rim Square ($90^\circ$ boundary):** Across `250` distorted convex cores with equal and unequal $K_i$ (`150` pentagons $k=5$, `100` quads $k=4$, even at $k_{\text{margin}} = 0.0^\circ$), **`0 / 250`** achieve zero macro escapes on the necessary $C_k + \text{rim}$ subgraph (and 4-rim squares leave $\ge 2$ escapes). A single hub forced to connect across a $\ge 90^\circ$ rim sector cannot simultaneously arm both rim exits and a core cycle edge with a strictly interior wing.
      2. **5-Rim Regular Pentagon ($72^\circ < 90^\circ$):** Immediately unlocks **zero-escape `PENT5`** with 100% strictly interior physical wing rays inside each collar triangle $(R_i, R_{i+1}, h_i)$, opening a wide **`17.61°` margin** ($r = 2.5$).
    - **First Sub-200v Macroscopic Super-Dome World Record (`196v / 388f`, `51v NS7`):** Replacing all six `8v NS8` wings of the 3-hub forced-cycle regular tetrahedron with Universal `7v NS7` gadgets cuts `24` vertices (`57v → 51v` cap, `220v → 196v` regular tet, $\min\deg = 4$) while simultaneously **shattering Round 11's height ceiling by `+15.3%`** — reaching **$Z_{\max}/D = 0.23600 = 1/4.237$**, **$2.1742\times$** flat regular-tetrahedron volume, **$\Theta_{\text{cap}} = 41.02^\circ$**, **74,884** exact 3D half-spaces $< 0$, certified in **`1 iter`** of 216-bit (`65-dps`) `mpmath.iv` Z3 CEGAR (`1,715e + 1,512x + 0f + 0 T4`, `wr = 0.9287`, `37.8s`) + 60/60 80-dps exact 3D nets ([`polyhedron_196v_ns7_r12_sub200_zm2360_certified.json`](../examples/champions/polyhedron_196v_ns7_r12_sub200_zm2360_certified.json), [`verify/verify_r12_superdome.py`](../verify/verify_r12_superdome.py)).

33. **266-Bit Finite-Height Certification of All-Time Zero-Deg-3 World Records (`87v` Lens & `104v` Regular Tetrahedron, Both `min_deg = 4`) (Round 12):**
    - Upgrading Round 11's asymptotic `87v` and `104v` zero-deg-3 constructions to **literal exact rational finite-height 3D coordinates $Q_i \in \mathbb{Q}^3$** (with compact $l$-scale $2^{-70}$ and 266-bit `80-dps` outward-rounded `mpmath.iv` Z3 CEGAR + 160-dps cap cross-checks + **60/60 300-dps full closed-3D Wilson spanning tree cross-checks** audited in [`verify/audit_r12_finite_z_87_104.py`](../verify/audit_r12_finite_z_87_104.py)) strictly dominates every earlier small-$V$ record:
      - **`87v / 170f` Lens (`min_deg = 4`):** [`polyhedron_87v_170f_zerodeg3_r12_finite_z_certified.json`](../examples/champions/polyhedron_87v_170f_zerodeg3_r12_finite_z_certified.json) reaches **$H_{\text{total}}/D = 2.505 \times 10^{-10}$** (**`245×` taller** than Round 8's degree-3 `87v` lens at $1.024 \times 10^{-12}$, with zero degree-3 vertices, ALL 5 Dual-Tree Z3 cases UNSAT with `wr = 0.7920`, `95/95` 160-dps cap + `60/60` 300-dps full closed-3D checks).
      - **`104v / 204f` Regular Tetrahedron (`min_deg = 4`):** [`polyhedron_104v_204f_regtet_zerodeg3_r12_finite_z_certified.json`](../examples/champions/polyhedron_104v_204f_regtet_zerodeg3_r12_finite_z_certified.json) reaches **$Z_{\max}/D = 4.899 \times 10^{-10}$** (**`2.00×` taller** and **`−8v` smaller** than Round 10's `112v` regular tet, `20,604` exact 3D half-spaces, 4× congruent `28v` caps, `wr = 0.5900`, `60/60` 160-dps + `60/60` 300-dps full closed-3D checks).

34. **Exhaustive `28v` Sharpness & Three Exact Sub-28v Obstruction Theorems (Round 12):**
    - Executing four exhaustive surgical attacks to break the `28v = 3 + 2 + 2 + 3×7` vertex budget (`cap_28v_3rim_zerodeg3.json`) under both `min_int_deg = 4` and `min_int_deg = 3`, Mode B and full Mode C — **100% exhaustive** `2,530` 6v acute topologies (`0 / 2,530`, `min_surv = 3`), `800` 7v obtuse `91.5°` topologies (`0 / 800`, `min_surv = 5`), `6` coupled double-pocket topologies (`25v–27v`), `2` coupled 7v hub-fan `H` orientations (`27v`, `0 / 9`), and all `43` concave-lift-feasible 1-edge contractions (`0 / 43`) — establishes **three exact geometric obstruction theorems** (all verified in ZERO-float64 exact `Fraction` arithmetic; see [`figures/r12_altitude_circle_obstruction.svg`](../figures/r12_altitude_circle_obstruction.svg) & [`figures/r12_sub28_campaign_dashboard.svg`](../figures/r12_sub28_campaign_dashboard.svg)):
      1. **Theorem 1 (Altitude-Circle Dichotomy & Coupled-Pocket Two-Way $l$-Bulldozing):** In any obtuse triangle $(C, B, l)$ ($\angle C l B > 90^\circ$), the two closed diameter disks $D_C$ (on $Cl$) and $D_B$ (on $Bl$) partition $100\%$ of $\operatorname{int}(C, B, l)$ along the altitude $l h$ (`4,851 / 4,851` exact rational grid points). For any CCW ordering $(C, d_A, d_B, B)$ around $l$, at least one hub strictly satisfies $\angle C d_A l > 90^\circ$ or $\angle B d_B l > 90^\circ$ (in `cap_28v`, both hold: $136.69^\circ$ and $143.10^\circ$). Deleting the critical barrier edge $(v_3, l)$ in any `25v–27v` pocket fusion opens cross-barrier drainage letting $l$ bulldoze that rim edge ($\kappa_l \gg \kappa_{\text{pocket}}$) while the opposite hub escapes.
      2. **Theorem 2 (Reflex-Corner Outer Rim Pocket Escape):** In any planar 3-vertex outer rim pocket $(p_1, p_2, p_3)$ at $R \in \{B, C\}$ separating $p_3$ from $R$ by the chain $p_1 - p_2 - d$, $\angle R p_2 p_1$, $\angle R p_2 d$, and $\angle R p_2 p_3$ cannot all be simultaneously acute (in `cap_28v`, $\angle B\,B_{p8}\,d_B = 174.06^\circ$ and $\angle C\,C_{p15}\,d_A = 179.44^\circ$). Hence $d \to p_2 \to R$ always survives whenever $d$ receives no child from the $v_3$-pocket.
      3. **Theorem 3 (`7v` Coupled-$H$ Upper-Reflex Half-Plane Incompatibility at $l$):** Although a 7-vertex `NS7` inside $(r, l, B)$ forbids $\{B\}$-only forests (`surv = 0`), whenever $H$ redirects a child to $l$, the upper CCW reflex angle $\angle C l r = 180.5^\circ > 180^\circ$ ($\det(C - l, r - l) < 0$) renders the kill half-planes for $l \to C$ and $l \to r$ strictly disjoint: large $\kappa(H)$ lets $H$ bulldoze $l \to C$ (freeing $r \to A/B$), while small $\kappa(H)$ lets $\mathrm{GlB}$ overpower $H$ (freeing $l \to r \to B$ or $r \to H \to l \to d_B \to B$).

35. **Direct Feature-Size ($f_{\min}/D$) Metric & Optimization Across Open Caps and Macroscopic 3D Polyhedra (Round 13):**
    - **Diagnostic Motivation (`feature_size_over_D` added to [`verify/verify_all.py`](../verify/verify_all.py)):** Measuring exact feature size $f_{\min}/D = \min_{v \notin e} \operatorname{dist}(v, \overline{e})/D$ across all 109 prior examples revealed that optimizing vertex separation $d_{\min}/D$ alone allowed sub-pocket apex triangles to flatten to $177^\circ$–$179.8^\circ$, leaving $f_{\min}/D$ **13×–644× worse** than $d_{\min}/D$ (and $3.9 \times 10^{15}\times$ worse on Barish's baseline: $f_{\min}/D = 3.86 \times 10^{-51}$). Across every champion, the tightest vertex-to-non-incident-edge pair was a near-collinear sub-pocket altitude, while the rest of each triangulation already had $f_{\min}/D \approx 1/700$–$1/900$.
    - **Track A — Open-Cap Feature-Size Breakthroughs (Exact `Fraction` + Pure Mode A Z3 UNSAT):** Using exact single-sector $C_3$ Z3 decomposition, coupled wedge-apex projection, and exact sub-pocket concavity LPs, direct optimization of $f_{\min}/D$ broke every open-cap record by **1.5×–8.6×**:
      - **6-Rim `S8` Overall Record:** [`cap_57v_6rim_s8_max_feature.json`](../examples/champions/cap_57v_6rim_s8_max_feature.json) — **$f_{\min}/D = 1/382.4$**, $d_{\min}/D = 1/191.7$ (**6.49×** over `s8_ultra_spread`, **1.74×** over archived Round 4 `1/665.7`).
      - **3-Rim Equilateral Flat-Rim `S8`:** [`cap_57v_3rim_s8_flatrim_max_feature.json`](../examples/champions/cap_57v_3rim_s8_flatrim_max_feature.json) — **$f_{\min}/D = 1/614.5$**, $d_{\min}/D = 1/210.0$ (**6.83×** over `s8_equil_spread`, **1.46×** over Round 4 `1/896.4`).
      - **6-Rim Flat-Rim `S8` ($Z_{\text{rim}} = 0$):** [`cap_57v_6rim_s8_flatrim_max_feature.json`](../examples/champions/cap_57v_6rim_s8_flatrim_max_feature.json) — **$f_{\min}/D = 1/623.3$** (**8.64×** over `6rim_s8_flatrim`).
      - **Zero-Deg-3 (`min_int_deg = 4`) `NS8` Caps:** [`cap_57v_6rim_ns8_zerodeg3_max_feature.json`](../examples/champions/cap_57v_6rim_ns8_zerodeg3_max_feature.json) reaches **$f_{\min}/D = 1/916.1$** (3.69×, first sub-1,000 zero-deg-3 cap!) and 3-rim flat-rim [`cap_57v_3rim_ns8_zerodeg3_max_feature.json`](../examples/champions/cap_57v_3rim_ns8_zerodeg3_max_feature.json) reaches **$f_{\min}/D = 1/1{,}287.2$** (3.08×, $d_{\min}/D = 1/224.6$).
      - **Symmetric Twin-Wing `F8`:** [`cap_57v_6rim_f8_max_feature.json`](../examples/champions/cap_57v_6rim_f8_max_feature.json) reaches **$f_{\min}/D = 1/1{,}721.0$** (2.76×).
      - **Mode B `90°` Wall Ablation:** Pushing sub-pocket apexes past the $90^\circ$ perpendicular wall immediately turns Mode B SAT (`0` fan clauses), proving Pure Mode A (`edgeScore` only) attains the full geometric feature-size ceiling on these topologies.
    - **Track B — Macroscopic 216-Bit Certified 3D Polyhedra & One-Ring Combos (All Pure Edge-Only: `0 ext / 0 fan`, verified by [`verify/verify_r11_tactile.py`](../verify/verify_r11_tactile.py)):**
      - **All-Time Best 3D Feature Size & 3D Spread (`min_deg = 4`):** [`polyhedron_220v_436f_r13_ns8_maxfmin_zm040_certified.json`](../examples/champions/polyhedron_220v_436f_r13_ns8_maxfmin_zm040_certified.json) — **$f_{\min}^{3\text{D}}/D = 1/1{,}466.7$** (**2.76×** over prior best `1/4,053`) AND **$d_{\min}/D = 1/229.3$** (**+28%** over prior 3D spread record `1/293.4`), at $Z_{\max}/D = 1/25.0$ (`1.209×` vol).
      - **Domed High-Feature-Size 3D (`min_deg = 4`):** [`polyhedron_220v_436f_r13_ns8_macro_zm080_certified.json`](../examples/champions/polyhedron_220v_436f_r13_ns8_macro_zm080_certified.json) — **$f_{\min}^{3\text{D}}/D = 1/2{,}192.3$**, $d_{\min}/D = 1/249.0$, **$Z_{\max}/D = 1/12.5$** (`1.417×` vol), $\theta_{3\text{D}} \in [0.71^\circ, 176.60^\circ]$.
      - **Balanced One-Ring 3D-Printable Combo (`min_deg = 4`):** [`polyhedron_220v_436f_r13_ns8_onering_zm090_certified.json`](../examples/champions/polyhedron_220v_436f_r13_ns8_onering_zm090_certified.json) — **$f_{\min}^{3\text{D}}/D = 1/2{,}505.4$**, $d_{\min}/D = 1/285.3$, **$Z_{\max}/D = 1/11.1$** (`1.470×` vol, $\Theta_{\text{cap}} = 7.59^\circ$), $\theta_{3\text{D}} \in [0.83^\circ, 175.96^\circ]$, $\delta_{\min} = 4.07 \times 10^{-4\circ}$.
      - **Symmetric Twin-Wing `F8` Feature-Size 3D (`min_deg = 3`):** [`polyhedron_220v_436f_r13_f8_maxfmin_zm050_certified.json`](../examples/champions/polyhedron_220v_436f_r13_f8_maxfmin_zm050_certified.json) — **$f_{\min}^{3\text{D}}/D = 1/3{,}532.6$** (**2.25×** over prior `F8` `1/7,940`), $d_{\min}/D = 1/368.6$, $Z_{\max}/D = 1/20.0$, $\theta_{\min} = 1.00^\circ$.

36. **Exact-Isosceles Full-Radius `Barish7` Architecture, 3.8×–4.8× Macroscopic 3D Feature-Size Breakthroughs ($f_{\min}/D = 1/388$, $d_{\min}/D = 1/78.0$), and Mode-B / Pocket-Free / Multi-Arm Obstructions (Round 14):**
    - **Geometric Discovery (Eliminating Corner Splitters):** Auditing Round 13's `S8` records revealed that `S8`'s extra corner splitters pinched every pocket gadget into a corner wedge (~14% of diameter $D$), hitting the quadratic altitude penalty $h_{\text{tip}} \propto r\phi^2$. Removing those splitters and embedding **six full-radius exact-isosceles `Barish7` (`S7`) gadgets** ($\alpha^* \approx 30^\circ\text{–}31^\circ$) with asymmetric gadget height stacking ($k(G_1) \gg k(G_2)$) shattered every 2D and 3D feature-size record under Pure Mode A / pure edge-only (`0` ext / `0` fan) with $\min\deg = 3$:
    - **Track 3 — Strictly Convex 2D Open-Cap World Records (Exact `Fraction` + Pure Mode A Z3 UNSAT via [`verify/verify_all.py`](../verify/verify_all.py)):**
      - **Overall 2D Cap Record (`57v / 100f`, 12-rim):** [`cap_57v_12rim_barish7_max_feature.json`](../examples/champions/cap_57v_12rim_barish7_max_feature.json) — **$f_{\min}/D = 1/209.3$** (**1.83×** over Round 13 `1/382.4`), $d_{\min}/D = 1/83.0$, $\theta \in [0.76^\circ, 177.34^\circ]$.
      - **6-Rim Flat-Rim Record (`57v / 106f`, $Z_{\text{rim}} = 0$):** [`cap_57v_6rim_barish7_flatrim_max_feature.json`](../examples/champions/cap_57v_6rim_barish7_flatrim_max_feature.json) — **$f_{\min}/D = 1/356.8$** (**1.75×** over Round 13 `1/623.3`, beating even Round 13's free-rim record), $d_{\min}/D = 1/167.8$.
      - **3-Rim Equilateral Flat-Rim Records (`57v / 109f`, $Z_{\text{rim}} = 0$):** [`cap_57v_3rim_barish7_flatrim_max_feature.json`](../examples/champions/cap_57v_3rim_barish7_flatrim_max_feature.json) reaches **$f_{\min}/D = 1/368.9$** (**1.67×** over Round 13 `1/614.5`, $d_{\min}/D = 1/144.1$), and spread companion [`cap_57v_3rim_barish7_flatrim_spread.json`](../examples/champions/cap_57v_3rim_barish7_flatrim_spread.json) reaches **$d_{\min}/D = 1/100.0$** (beating Round 7's `1/101.1` 3-rim spread record) with $f_{\min}/D = 1/371.2$.
    - **Track 1 — Macroscopic 216-Bit Certified 3D Polyhedra (`220v / 436f`, $\min\deg = 3$, pure edge-only `0 ext / 0 fan`, verified by [`verify/verify_r11_tactile.py`](../verify/verify_r11_tactile.py)):**
      - **Overall 3D Feature-Size Record:** [`polyhedron_220v_436f_r14_t3_maxfmin_zm050_certified.json`](../examples/champions/polyhedron_220v_436f_r14_t3_maxfmin_zm050_certified.json) — **$f_{\min}^{3\text{D}}/D = 1/387.9$** (**3.78×** over Round 13's `zm040` `1/1,466.7`), $d_{\min}/D = 1/113.8$, $Z_{\max}/D = 1/20.0$ ($1.253\times$ vol), $\theta_{3\text{D}} \in [0.60^\circ, 178.80^\circ]$.
      - **All-Time 3D Vertex-Separation & Domed Feature-Size Record:** [`polyhedron_220v_436f_r14_t3_domed_zm080_certified.json`](../examples/champions/polyhedron_220v_436f_r14_t3_domed_zm080_certified.json) — **$d_{\min}^{3\text{D}}/D = 1/78.0$** (**2.94×** over Round 13's `1/229.3`), **$f_{\min}^{3\text{D}}/D = 1/455.3$** (**4.82×** over Round 13 `zm080` `1/2,192.3`), $Z_{\max}/D = 1/12.5$ ($1.411\times$ vol).
      - **Super-Visible 1/10-Height Dome:** [`polyhedron_220v_436f_r14_t3_domed_zm100_certified.json`](../examples/champions/polyhedron_220v_436f_r14_t3_domed_zm100_certified.json) — **$Z_{\max}/D = 1/10.0$** ($1.519\times$ vol), **$f_{\min}^{3\text{D}}/D = 1/527.9$** (**2.78×** better than Round 13 `zm040` at 2.5× dome height), $d_{\min}/D = 1/101.5$.
    - **Structural Obstructions Confirmed (Tracks 2 & 3):**
      - *Pocket-Free Abstract Lifting Obstruction:* Exact concavity LPs on `42v`, `22v`, and `55v` clamshell show a $10^7\text{–}10^{14}\times$ outward curvature-amplification gap; all 35 single-edge flips and degree-3 vertex insertions on `42v` fail to close it.
      - *7-Vertex Convex Force-Child Floor under Mode B:* Across `15,746` convex-by-construction `(P, Z)` SA trials on 5v/6v gadgets ($\min\deg = 3$ allowed) and `10,000+` blind small caps ($V = 12..28$), **`0`** reached UNSAT under exact Z3 Mode B.
      - *Uniqueness of $C_3$ Hub Cores & `S8` Topology Rigidity:* $C_2, C_4, C_5$ hub cores are all SAT under Modes A & B ($k = 3$ is uniquely odd with polygon interior angle $< 90^\circ$); $S_6$ is SAT, $S_9/S_{10}$ strictly shrink inner altitudes, and all 14 single-edge flips on `S8` break pocket blocking.

37. **`TwinPeak7` Non-Stacked Roof Breakthrough (~3× Feature-Size Leap Across All 2D & 3D Categories: `1/70.9` 2D, `1/46.6` 2D Spread, `1/123.7` 3D) & General Non-Equilateral / Multi-Rim `28v` and `< 87v` Obstructions (Round 15):**
    - **Geometric Discovery (`TwinPeak7`, 7 interior vertices, $\min\deg = 3$):** Replacing two interior edges inside `Barish7` creates a 3-vertex non-stacked roof core (`core = 3`) with asymmetric curvature stacking ($\kappa_{b_1} \gg \kappa_{a_1} \gg \kappa_m \gg \text{traps}$), completely shattering `Barish7`'s symmetric stacked $45^\circ - \alpha/2$ ceiling (**`1/100.1`** $\to$ **`1/33.84`** isolated, **2.96×** wider with zero extra vertices!). By contrast, purely stacked multi-step `8v–15v` `Barish` variants strictly degrade under concavity of $Z$ (`1/103` to `1/152` or unsolvable).
    - **2D Open-Cap World Records (Exact `Fraction` + Pure Mode A Z3 UNSAT via [`verify/verify_all.py`](../verify/verify_all.py)):**
      - **Overall 2D Feature-Size & All-Time 2D Vertex-Separation Record (`57v / 100f`, 12-rim):** [`cap_57v_12rim_tp7_max_feature.json`](../examples/champions/cap_57v_12rim_tp7_max_feature.json) — **$f_{\min}/D = 1/70.91$** (**2.95×** over Round 14 `1/209.3`), **$d_{\min}/D = 1/46.55$** (beating Round 7's `1/60.5` AND even the 22v abstract benchmark `1/49.8`!), $\theta \in [2.04^\circ, 172.76^\circ]$.
      - **3-Rim Flat-Rim Feature-Size Record (`57v / 109f`, $Z_{\text{rim}} = 0$, flipped-collar corner-extended packing $D/L_{\text{avg}} = 3.24$):** [`cap_57v_3rim_tp7_flatrim_max_feature.json`](../examples/champions/cap_57v_3rim_tp7_flatrim_max_feature.json) — **$f_{\min}/D = 1/122.86$** (**3.00×** over Round 14 `1/368.9`), $d_{\min}/D = 1/85.50$, $\theta \in [0.915^\circ, 177.34^\circ]$.
      - **3-Rim Flat-Rim Vertex-Separation Record (`57v / 109f`, $Z_{\text{rim}} = 0$):** [`cap_57v_3rim_tp7_flatrim_spread.json`](../examples/champions/cap_57v_3rim_tp7_flatrim_spread.json) — **$d_{\min}/D = 1/83.52$** (beating Round 14 `1/100.0`), $f_{\min}/D = 1/127.24$, $\theta \in [0.971^\circ, 178.04^\circ]$.
    - **Macroscopic Finite-Height 3D World Records (`220v / 436f`, $\min\deg = 3$, pure edge-only `0 ext / 0 fan`, verified by [`verify/verify_r11_tactile.py`](../verify/verify_r11_tactile.py)):**
      - **Overall 3D Feature-Size Record:** [`polyhedron_220v_436f_r15_tp7_maxfmin_zm015_certified.json`](../examples/champions/polyhedron_220v_436f_r15_tp7_maxfmin_zm015_certified.json) — **$f_{\min}^{3\text{D}}/D = 1/123.70$** (**3.14×** over Round 14 `1/387.9`, **11.9×** over Round 13 zero-deg-3 `1/1,466.7`), $d_{\min}/D = 1/84.3$, $Z_{\max}/D = 1/66.7$ ($1.075\times$ vol), $\theta_{3\text{D}} \in [0.917^\circ, 177.34^\circ]$, certified at `dps=85` (94,612 exact HS, `1,727e / 0x / 0f`, 60/60 100-dps exact 3D nets).
      - **Domed 1/20-Height `TwinPeak7` Record (All 3D Face Angles $> 1^\circ$):** [`polyhedron_220v_436f_r15_tp7_domed_zm050_certified.json`](../examples/champions/polyhedron_220v_436f_r15_tp7_domed_zm050_certified.json) — **$f_{\min}^{3\text{D}}/D = 1/135.04$** (**2.87×** over Round 14 `zm050` at identical dome height), $d_{\min}/D = 1/83.5$, $Z_{\max}/D = 1/20.0$ ($1.252\times$ vol), **$\theta_{3\text{D}} \in [1.006^\circ, 177.98^\circ]$**, certified at `dps=100` (94,612 exact HS, `1,073e / 0x / 0f`, 60/60 115-dps exact 3D nets).
    - **Strengthened `28v` Cap & `87v` Closed-3D Sharpness Obstructions (Tracks V1 & V2):**
      - *General Non-Equilateral & Multi-Rim `28v` Sharpness (Track V2):* Closed all three remaining loopholes from Round 12 (arbitrary non-equilateral 3-rim, $\min\deg = 3$ allowed, and $n_{\text{rim}} \in \{4, 5, 6\}$). Proved 5 rim-shape-independent trigonometric obstructions (including a sharp $90.000^\circ$ obtuse-angle ceiling for $d$-central 2-pocket gadgets and mandatory guard/blocker vertices on arbitrary 3- and 4-rim boundaries), backed by **20,348 exact Mode-C checks** across all 10 non-isomorphic triangulations with $V_0 \le 6$, 422 directed optimizations, all 75 contractions of `cap_28v_3rim_stacked`, and 184 multi-rim hulls (`0` UNSAT).
      - *Symmetric `(1, 1)` + Rim-Reflection Lens Theorem & `< 87v` Obstructions (Track V1):* Proved that on an obtuse 3-rim triangle ($\angle C \in [142^\circ, 153^\circ]$), macroscopic rim reflection kills both cross-split classes `(AB, BC)` and `(BC, AB)` with $O(1)$ overlap (`min_ov = 3.60`), reducing any $\le 85v$ lens to finding a single $\le 44v$ cap blocking `1p` + just 1 split. Exhaustive search over `28v–44v` single-/two-hub `Barish7` caps (`0` UNSAT due to 2-hop detour & off-path pocket drainage), all `62v` bottom-cap ablations (`61v`/`54v`), and `70v` half-turn rhombus tetrahedra (`48/58` cut classes killed macroscopically, `10` unkillable by isolated `11v` caps) found no `< 87v` closed counterexample.

38. **70-Vertex Zero-Degree-3 Finite-Z Polyhedron (`min_deg = 4`, `10^148×` Taller Caps), Weak-Cap `W = 8` Structural Floor, & Exact Universal `270°` Obstruction Theorems (Round 16):**
    - **Zero-Degree-3 Finite-Z `70v / 136f` Record ([`polyhedron_70v_136f_zerodeg3_r16_finite_z_certified.json`](../examples/champions/polyhedron_70v_136f_zerodeg3_r16_finite_z_certified.json), verified standalone by [`verify/verify_r16_70v_zerodeg3.py`](../verify/verify_r16_70v_zerodeg3.py)):** Following Shiota & Kamata's 70-vertex 2-strong + 2-weak tetrahedron (which used our stacked `28v` cap and `8v` blocker with `12` deg-3 vertices in 136f / `52` in 88f and $s = 2^{-528}$, noting `cap_28v_3rim_zerodeg3` stopped at guard angle $\beta = 95.54^\circ < 99.19^\circ$), we shattered the $95.54^\circ$ ceiling via two exact geometric transformations:
      1. *Curvature-Invariant $L_{CB}$ Linear Tilt:* Adding $\alpha_{\text{tilt}}\cdot L_{CB}(x,y)$ (zero on line $CB$) to $Z_v$ for all $v \neq A$ leaves all 74 non-$A$ interior folds and all 24 non-$r$ vertex curvatures identically invariant while lowering $A$ below the single blocking face `(r, C, l)`, opening $\beta$ to **$102.00^\circ$** ($\gamma + \beta = 169.38^\circ + 102.00^\circ = \mathbf{271.38^\circ > 270^\circ}$).
      2. *Homothetic $H$-Cluster Blowup ($M = 10^{12}$):* Scaling the 9-vertex microscopic $H$-cluster around hub $r$ by $10^{12}$ lifts $d_{\min}/D$ to $8.55 \times 10^{-31}$ ($8{,}200\times$ wider than Shiota & Kamata's $1.04\times 10^{-34}$) and enables direct finite-Z certification at $s_{\text{strong}} = 10^{-11}$ ($Z_{\text{strong}}/D = 7.78 \times 10^{-14}$, **$10^{148}\times$ taller**) and $s_{\text{weak}} = 10^{-4}$ ($Z_{\text{weak}}/D = 9.81 \times 10^{-7}$, **$10^{155}\times$ taller**), with **0 degree-3 vertices (`min_deg = 4`)**, **9,112 / 9,112** exact LCM-integer strict 3D half-spaces, **0 / 63,800** uncovered weak trees using only **63** paths at 120-dps `mpmath.iv`, UNSAT strong caps at 90-dps `mpmath.iv` (`wr = 0.1913`), and **60/60** 300-dps full closed-3D Wilson checks—cutting our prior zero-deg-3 record (`87v`) by **17 vertices**.
    - **Weak-Cap `W = 8` Structural Floor (Track A):** Exhaustive first-order, polygonal/flat-edge, finite-height 3D, and 2-guard searches for $W = 1..7$ interior vertices never reached 0 surviving trees (closest exact hits: `2/76` at $W=4$ polygonal, `3/936` at $W=6$ polygonal, `3/2,784` at $W=7$ polygonal, `5/10,882` at $W=7$ triangulated), showing `T3` was not bloated by $\min\deg = 4$: both `vertex70` (octahedron pockets) and `vertex100` (stacked) share the same `1 (sealer) + 1 (anchor) + 3 + 3 = 8` architecture.
    - **Two Exact Universal `270°` Obstruction Theorems & Real-3D 1-Strong Breakthrough (Track C):**
      1. *Universal `270°` Matching Barrier for Flat Frames:* On every triangulated convex polyhedral frame ($V_0 \ge 4$) using shallow caps—even with empty faces and mutual-guarding shared seams—requiring $\alpha_i + \beta_i > 270^\circ$ forces $S_{\text{strong}} \ge 2$ always (and real-3D $k$-gonal pyramids remain strictly $< 270^\circ$ even at $k=12$: $238.67^\circ$).
      2. *Shallow-Limit `270°` Jordan-Curve Obstruction:* For any shallow convex cap ($z = \varepsilon H, \varepsilon \to 0^+$) with any $W$ and 1 flat guard triangle, closing any simple dual path forms a Jordan curve with uniform winding sign, and exact Minkowski-cone comparison proves the guard kills **zero** additional spanning trees whenever $\max(\alpha_r + \beta_r, \alpha_Y + \beta_Y) \le 270^\circ$ (verified to 384-bit exact dyadic precision).
      3. *Finite-Height 17v Bulging-Tent Weak Cap & Real-3D 1-Strong Tetrahedron:* Finite height breaks the Jordan-curve barrier down to $\alpha_{\text{flat}} + \beta > 180^\circ$, yielding an explicit exact-rational strictly convex 7-vertex, 10-face **1-strong tetrahedron** (`40/40` convexity checks, all 6 guard sums $> 270.05^\circ$; $V = 7 + S_{\text{strong}} + 6W$, `80v` with only **1** strong cap).

39. **Polygonal Strong-Cap, Finite-Height Sub-270° Bulging Weak-Cap, and Coupled-68v Sub-70v Obstructions (Round 17):**
    - **Track A — Polygonal Strong-Cap Obstructions (`< 28v`):** Exhaustive search over `388` realizable 5v/6v polygonal gadgets and `20v–27v` polygonal strong caps uncovered four *abstractly* UNSAT polygonal gadgets/caps (`Poly5_Pent`, `Poly6_Asym`, `Poly6_RightBarish`, and a `21v` abstract polygonal strong cap), yet every 3D strictly convex realization is blocked by three exact proved theorems:
      1. *2v Flat-Quad Pocket Replacement Obstruction:* Flattening a 3v pocket into a 2v flat-quad pocket forces the outer diagonal collinearly across the quad, collapsing the pocket-trapping curvature barrier.
      2. *Convex-Arch Turning-Angle Obstruction:* Any 5v/6v polygonal force-child gadget requires non-convex inward turning along its flat-polygon boundary arch to trap both exit directions simultaneously.
      3. *4-Step `w_H2`-Necessity Theorem:* Eliminating `w_H2` in a polygonal core without restoring the full 7v/8v hub pocket always leaves a surviving 4-step escape chain.
    - **Track B — Sub-270° Finite-Height Bulging Weak-Cap Obstructions:** Proved the *$360^\circ$ Saturation Theorem* and *Gauss–Bonnet Ceiling* bounding how much finite 3D bulging can lower the guard threshold below $270^\circ$. Finite height cuts $W = 7$ survivors in half (`30 / 12,208`, radial star cuts `r_cuts = []`), leaving our Round 16 `17v` (`1 + 8 + 8`) bulging-tent cap as the smallest verified sub-$270^\circ$ weak cap.
    - **Track C — Direct `cap_28v` Ablations & Coupled `68v`/`69v` Closed-3D Audit:** All `50 / 50` single-vertex deletions and all `61 / 61` interior edge contractions of `cap_28v_3rim_zerodeg3` (as well as coupled `68v`/`69v` 2-strong + 2-weak assemblies) admit explicit 300-dps zero-overlap unfoldings even under hybrid non-local path CEGAR. Positive structural finding: stripping 5 interior vertices (`23v`) remains UNSAT when guarded externally by Weak Cap 2's $161.38^\circ$ face, highlighting why the 4-cap seam coupling is the binding constraint at $V = 70$.

40. **All-Time Fewest Faces Overall (`70v / 78f / 146e` Finite-Z Non-Triangulated World Record, Lean 4 Verified) & C++17 Non-Barish Global 3D Frontier (Round 18):**
    - **Fewest-Faces World Record (`70v / 78f`, 10 Full Faces Below Shiota & Kamata's `70v / 88f`, [`polyhedron_70v_78f_r18_finite_z_certified.json`](../examples/champions/polyhedron_70v_78f_r18_finite_z_certified.json), verified standalone by [`verify/verify_r18_70v_78f.py`](../verify/verify_r18_70v_78f.py) & formalized in Lean 4 [`Tet70Faces78.lean`](../lean/Durer/Champions/Tet70Faces78.lean)):** Coplanar edge-merging (`flat_edges`) on our Round 16 zero-deg-3 70-vertex half-turn tetrahedron reaches the exact fixed-plan maximum of **22 flat edges per strong cap** (`0 / 64` size-23 subsets feasible on fixed 2D coordinates; vs. 17 in Shiota & Kamata) plus **7 flat edges per weak cap** (`58` total flat edges, all 6 tetrahedron seams intact), collapsing `136` triangles down to **`78` strictly convex polygonal facets** (`28` triangles, `42` quadrilaterals, `8` pentagons; `146` edges; Euler $70 - 146 + 78 = 2$; cap partition `29 + 29 + 10 + 10`):
      - **Exact 3D Polygonal Convexity:** `5,168 / 5,168` exact LCM-integer strict 3D half-spaces $< 0$, `292 / 292` exact coplanarity checks $= 0$, `292 / 292` strict 2D polygon corner turns $> 0$, exact half-turn Euclidean congruence (`Cap 0 ≅ Cap 1`, `Cap 2 ≅ Cap 3`).
      - **Direct Finite-Z Certification ($> 10^{146}\times$ Taller than $2^{-528}$):** Certified at $s_{\text{strong}} = 10^{-13}$ ($Z_{\text{strong}}/D = 6.21 \times 10^{-16}$) and $s_{\text{weak}} = 10^{-4}$ ($Z_{\text{weak}}/D = 9.81 \times 10^{-7}$):
        - *Weak Caps 2 & 3 (+ quad guards `poly#0`, `poly#29`):* **0 / 3,021** uncovered polygonal spanning trees via **47** polygonal dual paths certified in 120-dps `mpmath.iv` ($\min\text{margin} = 4.18 \times 10^{-26}$).
        - *Strong Caps 0 & 1:* `PolygonalExactR8Certifier` at **100-dps `mpmath.iv`** proves UNSAT (`202` edge + `6` fan clauses, `wr = 0.2861 < 1.0`, every clause strictly between distinct polygons).
        - *Independent 200-dps Full Closed-3D Polygonal Cross-Check:* **100 / 100** uniformly random polygonal spanning trees overlap (`min_area = 1.235e-40`).
    - **Tracks B & C — Native C++17 Global Non-Barish 3D Frontier ($> 15\text{M}$ Evaluations, $V \in [12, 49]$):** Broad `g++ -O3` adversarial search over non-Barish global 3D hulls, dual sunhats, macroscopic `abstract_cap_22v` lenses, and 3-rim open caps found no `0`-survivor polyhedron below `70v` (best survival rates: `0.018%` (`18 / 100k`) at `44v` blind primal, `0.019%` at `40v` macroscopic `abstract_cap_22v` lens, `0.064%` at `30v` lens, `0.145%` on a `38v / 24f` all-pentagon dual sunhat, and `0.070%` / `0.109%` on `20v` / `17v` 3-rim open caps), diagnosing a universal 2-spike spindle attractor with a smooth exponential tail ($\sim 0.85^F$).
