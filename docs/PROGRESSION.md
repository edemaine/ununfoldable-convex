# Research Progression Chronicle (Rounds 0–6)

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
| [`polyhedron_220v_436f_167deg_zerodeg3.json`](../examples/champions/polyhedron_220v_436f_167deg_zerodeg3.json) | Closed 3D polyhedron | 220 | 436 | 4 | — | $167.1338^\circ$ | $-4.85$ / $-5.49$ | 17 / 183 |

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
   counterexample** (`polyhedron_220v_436f_167deg_zerodeg3.json`, $V = 220$, $F = 436$,
   $\min \deg = 4$, $\theta_{\max} = 167.13^\circ$, 94,612 exact 3D half-spaces $< 0$).

---

## Round 4: 28v Single Bent-Arm Hub Cap, 104v Tet Polyhedron, 165.45° NS8 Limit, and Zero-Zoom Drawability

| File | Type | $V$ | $F$ | $\min d_{\text{int}}$ | Stacked? | $\theta_{\max}$ | $\log_{10}(d_{\min}/D)$ | $P / Z$ denom bits |
| :--- | :--- | ---: | ---: | ---: | :---: | ---: | ---: | ---: |
| [`cap_28v_3rim_stacked.json`](../examples/champions/cap_28v_3rim_stacked.json) | 3-rim convex cap | 28 | 51 | 3 | Yes | $179.9942^\circ$ | $-32.65$ | 145 / 381 |
| [`r4_polyhedron_104v_204f_tet.json`](../examples/history/r4_polyhedron_104v_204f_tet.json) | Closed 3D polyhedron | 104 | 204 | 3 | — | $179.9989^\circ$ | $-37.47$ / $-47.49$ | 193 / 487 |
| [`r4_polyhedron_153v_302f_lens.json`](../examples/history/r4_polyhedron_153v_302f_lens.json) | Closed 3D polyhedron | 153 | 302 | 3 | — | $179.9993^\circ$ | $-5.70$ / $-6.14$ | 81 / 267 |
| [`r4_cap_57v_3rim_165deg_zerodeg3.json`](../examples/history/r4_cap_57v_3rim_165deg_zerodeg3.json) | 3-rim convex cap | 57 | 109 | 4 | No | $165.4506^\circ$ | $-8.09$ | 27 / 27 |
| [`cap_57v_6rim_drawable_zerozoom.json`](../examples/champions/cap_57v_6rim_drawable_zerozoom.json) | 6-rim convex cap | 57 | 106 | 3 | No | $176.1629^\circ$ | $-1.80$ | 10 / 34 |
| [`cap_57v_3rim_drawable_regular_tet.json`](../examples/champions/cap_57v_3rim_drawable_regular_tet.json) | 3-rim convex cap | 57 | 109 | 3 | No | $176.1777^\circ$ | $-2.10$ | 9 / 30 |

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
4. **Zero-Zoom Drawability & 3-Digit Integer Grid Champions (still unbeaten in Round 5!):**
   - **6-rim zero-zoom champion** ([`cap_57v_6rim_drawable_zerozoom.json`](../examples/champions/cap_57v_6rim_drawable_zerozoom.json)):
     $d_{\min}/D = 0.01569 = 1/63.7$ ($\log_{10} = -1.80$, **+33.0 orders of magnitude**
     above Barish!), $\text{alt}_{\min}/D = 1.50 \times 10^{-3}$, $\theta \in [0.93^\circ, 176.16^\circ]$,
     10-bit $P$ / 34-bit $Z$ — every single vertex and triangle is directly visible at 1× scale with zero zoom insets.
   - **3-rim regular-triangle drawable champion** ([`cap_57v_3rim_drawable_regular_tet.json`](../examples/champions/cap_57v_3rim_drawable_regular_tet.json)):
     $d_{\min}/D = 1/124.5$, $\theta \in [1.61^\circ, 176.18^\circ]$, 9-bit $P$ / 30-bit $Z$.
   - **3-digit pure-integer 2D grids:** [`cap_57v_3rim_drawable_3digit_int.json`](../examples/champions/cap_57v_3rim_drawable_3digit_int.json)
     ($[-500, 500]^2$) and [`cap_57v_6rim_drawable_3digit_int.json`](../examples/champions/cap_57v_6rim_drawable_3digit_int.json)
     ($[-950, 950]^2$), both with exact integer 2D coordinates ($P$ denom = 1) and 27-bit $Z$.
   - **Drawable zero-deg-3 & max-$\theta_{\min}$ variants:**
     [`cap_57v_3rim_ns8_drawable_zerodeg3.json`](../examples/champions/cap_57v_3rim_ns8_drawable_zerodeg3.json)
     ($\min d_{\text{int}} = 4$, $d_{\min}/D = 1/327.9$, $\theta_{\min} = 1.41^\circ$, 9b/17b),
     [`cap_57v_3rim_f8_max_thetamin.json`](../examples/champions/cap_57v_3rim_f8_max_thetamin.json)
     ($\theta_{\min} = 2.38^\circ$, 9b/17b), and
     [`polyhedron_220v_436f_drawable_tet.json`](../examples/champions/polyhedron_220v_436f_drawable_tet.json)
     ($V = 220$, $F = 436$, top cap $d_{\min}/D = 1/120.5$, 14-bit $P$).

---

## Round 5: Sub-100 Closed 3D Polyhedra, "One Ring" Pareto Frontier, and Sub-160° Multi-Wall Breakthroughs

| File | Type | $V$ ($n_{\text{rim}}$) | $F$ | $\min d$ | Stacked? | $\theta_{\max}$ | $\log_{10}(d_{\min}/D)$ | $P / Z$ denom bits |
| :--- | :--- | ---: | ---: | ---: | :---: | ---: | ---: | ---: |
| [`polyhedron_87v_170f_lens.json`](../examples/champions/polyhedron_87v_170f_lens.json) | Closed 3D lens | **87** (3) | **170** | 3 | — | $179.9974^\circ$ | $-34.05$ / $-34.80$ | 149 / 398 |
| [`polyhedron_97v_190f_one_ring_zerodeg3.json`](../examples/champions/polyhedron_97v_190f_one_ring_zerodeg3.json) | Closed 3D lens | **97** (3) | **190** | **4** | — | $178.1699^\circ$ | $-13.24$ / $-13.13$ | 53 / 160 |
| [`r5_cap_31v_3rim_one_ring_zerodeg3.json`](../examples/history/r5_cap_31v_3rim_one_ring_zerodeg3.json) | 3-rim convex cap (R5; polished in R6) | **31** (3) | **57** | **4** | No | $168.1641^\circ$ | $-12.37$ | 48 / 40 |
| [`cap_57v_3rim_one_ring_truescale_170deg.json`](../examples/champions/cap_57v_3rim_one_ring_truescale_170deg.json) | 3-rim convex cap | 57 (3) | 109 | **4** | No | $169.9793^\circ$ | $-2.77$ | **11 / 14** |
| [`cap_93v_3rim_161deg_zerodeg3.json`](../examples/champions/cap_93v_3rim_161deg_zerodeg3.json) | 3-rim convex cap | 93 (3) | 181 | **4** | No | $161.1727^\circ$ | $-5.94$ | 27 / 37 |
| [`cap_123v_3rim_158deg_zerodeg3.json`](../examples/champions/cap_123v_3rim_158deg_zerodeg3.json) | 3-rim convex cap | 123 (3) | 241 | **4** | No | **$158.3342^\circ$** | $-7.99$ | 34 / 44 |
| [`cap_120v_27rim_157deg_zerodeg3.json`](../examples/champions/cap_120v_27rim_157deg_zerodeg3.json) | 27-rim convex cap | 120 (27) | 211 | **4** | No | **$157.7628^\circ$** | $-7.46$ | 27 / 24 |

**Key advances in Round 5:**

1. **Breaking the 100-Vertex Barrier in 3D — `87v / 170f` & `97v / 190f` Zero-Deg-3 Lens Polyhedra:**
   - Combining the Round 4 28v bent-arm cap with an **asymmetric 2-cap lens** — gluing
     a 28v top cap $C_+$ to a 62v 2-piece-immune bottom cap $C_-$ composed of a central
     hub $r$, an 8v blocker $T_3$ in sector $(C, A, r)$, and two embedded 28v bent-arm
     sub-caps $K_1, K_2$ (with $K_2$ reflected so its degree-3 rim vertex sits at $r$) —
     slashed the closed 3D record from 104v down to **87 vertices / 170 faces**
     ([`polyhedron_87v_170f_lens.json`](../examples/champions/polyhedron_87v_170f_lens.json),
     **$-68.5\%$ vs. Barish's 276v**, all 14,280 exact 3D half-spaces $< 0$, exact Z3
     UNSAT on $C_+$, 1-piece $C_-$, and all three 2-piece rim splits of $C_-$).
   - Applying the exact same lens blueprint with our new 31v zero-deg-3 NS8 bent-arm cap
     ($31 + 69 - 3 = 97$) produced the first **sub-100-vertex, zero-degree-3 closed 3D
     counterexample** ([`polyhedron_97v_190f_one_ring_zerodeg3.json`](../examples/champions/polyhedron_97v_190f_one_ring_zerodeg3.json),
     $V = 97$, $E = 285$, $F = 190$, $\min\deg = 4$ everywhere, $\theta_{\max} = 178.17^\circ$,
     17,860 exact 3D half-spaces $< 0$, **$-55.9\%$** vs. Round 3's 220v zero-deg-3 record).

2. **The Two-Point "One Ring" Zero-Deg-3 Pareto Frontier (`31v / 97v` vs. `57v` 1× True Scale):**
   - Replacing all three 7v stacked pockets in the 28v bent-arm cap with 8v non-stacked
     NS8 gadgets and lifting the 23v macro cap and 8v core pocket $H$ via decoupled exact
     LPs produced [`r5_cap_31v_3rim_one_ring_zerodeg3.json`](../examples/history/r5_cap_31v_3rim_one_ring_zerodeg3.json)
     (superseded in Round 6 by the polished [`cap_31v_3rim_one_ring_zerodeg3.json`](../examples/champions/cap_31v_3rim_one_ring_zerodeg3.json)):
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
     - **Overall strictly convex record:** [`cap_120v_27rim_157deg_zerodeg3.json`](../examples/champions/cap_120v_27rim_157deg_zerodeg3.json)
       ($120\text{v} / 211\text{f}$, 27-rim, $6 \times \text{MW15}$, $k=3$, **$\theta_{\max} = 157.7628^\circ$**,
       27b/24b, $-22.24^\circ$ below $180^\circ$ and within **$0.26^\circ$** of the proven
       $157.500^\circ$ single-layer $k$-wall lower bound!).

---

## Round 6: Zero-Splitter Strictly Convex Caps, `31v` Polish, Blind & Open-Spiral Benchmarks, and Landscape Obstruction Theorems

| File | Type | $V$ ($n_{\text{rim}}$) | $F$ | $\min d_{\text{int}}$ | Z3 Mode | $\theta_{\min}$ | $\theta_{\max}$ | $d_{\min}/D$ ($\log_{10}$) | $P / Z$ bits |
| :--- | :--- | ---: | ---: | ---: | :---: | ---: | ---: | ---: | ---: |
| [`cap_54v_3rim_nosplitter_ns8_spread.json`](../examples/champions/cap_54v_3rim_nosplitter_ns8_spread.json) | **3-rim convex cap** (zero splitters, NS8) | **54** (3) | **103** | **4** | Mode A (pure) | $0.2640^\circ$ | $179.4493^\circ$ | $1/396.0$ ($-2.60$) | **10 / 24** |
| [`cap_51v_6rim_nosplitter_barish7.json`](../examples/champions/cap_51v_6rim_nosplitter_barish7.json) | **6-rim convex cap** (zero splitters, Barish7) | **51** (6) | **94** | 3 | Mode A (pure) | $0.0549^\circ$ | $179.4237^\circ$ | $1/483.1$ ($-2.68$) | **11 / 30** |
| [`cap_31v_3rim_one_ring_zerodeg3.json`](../examples/champions/cap_31v_3rim_one_ring_zerodeg3.json) | **3-rim convex cap** (R6 polish, $\kappa_r=3.96\times 10^7$) | **31** (3) | **57** | **4** | Mode B | $0.0000^\circ$ | **$168.0213^\circ$** | $4.48\times 10^{-13}$ ($-12.35$) | 47 / 47 |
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
     [`cap_31v_3rim_one_ring_zerodeg3.json`](../examples/champions/cap_31v_3rim_one_ring_zerodeg3.json)
     (moving the Round 5 version to [`r5_cap_31v_3rim_one_ring_zerodeg3.json`](../examples/history/r5_cap_31v_3rim_one_ring_zerodeg3.json)):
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

## Key Minimality & Obstruction Theorems

Several sharp structural boundaries emerged from exhaustive search, exact convex LP
diagnostics, and Z3 verification across Rounds 1–6:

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
