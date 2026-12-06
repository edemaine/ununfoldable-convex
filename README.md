# Verified Counterexamples to Dürer's Conjecture

A curated, machine-verified archive of strictly convex triangulated open caps,
closed 3D polyhedra, and **1:1 true-scale 3D-printable / paper-craft models**
that admit **no non-overlapping edge unfolding** (counterexamples to Dürer's
conjecture), together with standalone **100% exact-rational (`Fraction`) + Z3**
and **200-to-266-bit outward-rounded interval-arithmetic (`mpmath.iv`)
finite-height** verifiers and publication-grade vector figures.

Every JSON example in `examples/` is stored with exact rational (or exact integer)
coordinates and verified with **zero float64 screening** by
[`verify/verify_all.py`](verify/verify_all.py) (and for macroscopic finite-height
3D certificates, [`verify/verify_r10_superdome.py`](verify/verify_r10_superdome.py),
[`verify/audit_r10_noncap_small_v.py`](verify/audit_r10_noncap_small_v.py),
[`verify/verify_r9_physical.py`](verify/verify_r9_physical.py),
[`verify/verify_r8_finite_z.py`](verify/verify_r8_finite_z.py),
[`verify/verify_onering_standalone.py`](verify/verify_onering_standalone.py), and
[`verify/verify_finite_z_standalone.py`](verify/verify_finite_z_standalone.py)).
All metrics in the tables below are auto-computed directly from the JSON files and
archived in [`catalog.json`](catalog.json).

![Verified Record Progression (Rounds 0–10)](figures/progression_pareto.png)
*(Vector version: [`figures/progression_pareto.svg`](figures/progression_pareto.svg))*

---

## Round 10 Highlights

- **Track 1 — Tallest Certified Super-Dome (`Z_max/D = 0.19500 = 1/5.13`) & `55.3×` Tactile Dihedral Champions (`δ_min = 1.526e-3°`, `κ = 10^7.07`):**
  Three new 216-bit (`65-dps`) outward-rounded `mpmath.iv` certified 220v / 436f regular tetrahedra ($\min\deg = 4$, verified by [`verify/verify_r10_superdome.py`](verify/verify_r10_superdome.py) + 60/60 80-dps exact 3D unfolding cross-checks, with 1:1 100 mm STL/OBJ meshes & raw hairline SVGs in [`models/`](#11-true-scale-3d-printable--paper-craft-models-models)):
  - **New Tallest Certified Counterexample (`Z_max/D = 1/5.13`, `2.0023×` Flat Tet Vol):** [`polyhedron_220v_436f_ns8_r10_tall_superdome_certified.json`](examples/champions/polyhedron_220v_436f_ns8_r10_tall_superdome_certified.json) & [`cap_57v_ns8_r10_tall_superdome_certified.json`](examples/champions/cap_57v_ns8_r10_tall_superdome_certified.json) — **$Z_{\max}/D = 0.19500 = 1/5.13$**, **$\Theta_{\text{cap}} = 31.66^\circ$**, **$2.0023\times$** flat regular-tetrahedron volume, $\min\deg = 4$, 94,612 exact 3D half-spaces $< 0$ (shattering R9's `0.18980` ceiling; alongside structural proofs of the **`3 → 0` Shielding Obstruction** on `60v` inner-ring domes and **Theorem 4 Euler-Tour Subtree Unfolding** diagnostics on `HEX6 111v`).
  - **Tactile-Dihedral Champion (`55.3×` Sharper Minimum Crease, `65.2×` Lower $\kappa_{\text{ratio}}$!):** [`polyhedron_220v_436f_ns8_r10_tactile_dihedral_certified.json`](examples/champions/polyhedron_220v_436f_ns8_r10_tactile_dihedral_certified.json) & [`cap_57v_ns8_r10_tactile_dihedral_certified.json`](examples/champions/cap_57v_ns8_r10_tactile_dihedral_certified.json) — Guided by the **Quadratic Coupling Law** for $\delta_{\min}$, simultaneous perpendicular diamond inflation lifts **$\delta_{\min} = 1.5262 \times 10^{-3\circ}$** ($55.3\times$ R9!) and crushes **$\kappa_{\text{ratio}} = 10^{7.07}$** ($65.2\times$ lower!), at $Z_{\max}/D = 0.12000 = 1/8.33$ ($1.654\times$ tet vol), $d_{\min}/D = 1/325.9$, $\min\deg = 4$.
  - **Tactile Fat-1× Pure Edge-Only Zero-Deg-3 Champion (`0` Fan Clauses!):** [`polyhedron_220v_436f_ns8_r10_tactile_fat1x_certified.json`](examples/champions/polyhedron_220v_436f_ns8_r10_tactile_fat1x_certified.json) & [`cap_57v_ns8_r10_tactile_fat1x_certified.json`](examples/champions/cap_57v_ns8_r10_tactile_fat1x_certified.json) — **$\theta_{3\text{D}} \in [1.046^\circ, 174.64^\circ]$**, **$d_{\min}/D = 1/312.8$**, **$Z_{\max}/D = 1/8.33$** ($1.621\times$ tet vol), **$\delta_{\min} = 5.359 \times 10^{-4\circ}$** ($19.4\times$ R9), $\kappa_{\text{ratio}} = 10^{7.94}$, $\min\deg = 4$, certified with **0 vertex-fan witnesses** (`4,237` edge + `162` ext clauses). *(Round 9's `ns8_r9_physical_zm12` at $d_{\min}/D = 1/293.4, \theta_{\min} = 1.065^\circ$ and `f8_r9_physical` at $\theta_{\min} = 2.166^\circ$ remain in `champions/` as distinct Pareto leaders!)*
- **Track 2 — Sealing the `150.000°` Strictly Convex Barrier (3D Spherical-Gauss-Map Obstruction + General Mode B Dichotomy & 4-Line Acute-Cap Theorem):**
  - **3D Spherical-Gauss-Map Anti-Delaunay Obstruction Theorem:** Proves that while finite 3D height lets spherical solid angle escape planar Stokes on steep cones ($37.95\times$ on an $89.93^\circ$ $C_6$ mesa-cliff), preserving any acute 3D blocking turn $\angle_{3\text{D}}(A,a,m) < 90^\circ$ forces $s_{\text{in}} < 1/\sqrt{\lambda}$ and strictly caps $K_{\text{core}}/K_{\text{wall}} < 1/((\sqrt{\lambda}-1)(\sqrt{\lambda+1}+\sqrt{\lambda}))$ (a 5.2–5.7 order gap on `SYM20`). Across **293** strictly convex $< 150^\circ$ macroscopic 3D shapes + C++ CEGAR minimax optimization, disjoint collisions reach `28.8%–65.6%` on meandering trees, yet **`ONLY-disjoint ≤ 0.25%`** (`0 / 293` un-unfoldable).
  - **General Mode B Dichotomy & 4-Line Acute-Cap Theorem ($s \to 0^+$):** Proves for **every** interior and convex rim vertex that every strict General Mode B overlap falls into either Case 1 (Backward-Curl — the *only* case possible at convex rim vertices, impossible for leaf children) or Case 2 (Parent-Pinch — interior only, strictly subsumed by Mode A!). Verified with `0 / 100,000` random-fan violations, `0 / 106` `< 149.5°` caps UNSAT, and `4 / 4` free-form SA optima SAT — yielding a **4-line proof** that every acute cap ($\theta_{\max} < 90^\circ$) unfolds monotonically without Mode A, Interior Mode B, or Rim Mode B overlap for arbitrary $\kappa_v > 0$.
- **Track 3 — Finite-Height Certified `94v` Zero-Deg-3 Lens & `112v` Regular Tetrahedron (+ Non-Cap & 3-Cycle Structural Analysis):**
  Both Round 9 zero-deg-3 vertex records are now upgraded to **266-bit (`80-dps`) outward-rounded `mpmath.iv` finite-height certification** + **60/60 300-dps full closed polyhedron** Wilson cross-checks (verified standalone by [`verify/audit_r10_noncap_small_v.py`](verify/audit_r10_noncap_small_v.py), with 1:1 100 mm STL/OBJ meshes in `models/`):
  - **Smallest Finite-Z Certified Zero-Deg-3 Closed Polyhedron (`-3v` vs. R8 `97v`):** [`polyhedron_94v_184f_zerodeg3_r10_finite_z_certified.json`](examples/champions/polyhedron_94v_184f_zerodeg3_r10_finite_z_certified.json) — **$V = 94$, $E = 276$, $F = 184$, $\min\deg = 4$**, **$H_{\text{total}}/D = 5.005 \times 10^{-10}$**, 16,744 exact 3D half-spaces $< 0$, ALL 5 Z3 cases (`C_+ 1p, C_- 1p, AB, BC, CA`) 266-bit `mpmath.iv` UNSAT (`wr = 0.7960`) + `60/60` 300-dps full closed 3D nets! *(Round 8's `97v` lens remains in `champions/` as the tallest sub-100 finite-Z zero-deg-3 lens at $H/D = 1/17,751$.)*
  - **Smallest Finite-Z Certified True Regular Tetrahedron (`-108v / -49.1%` vs. R8 `220v`!):** [`polyhedron_112v_220f_regtet_zerodeg3_r10_finite_z_certified.json`](examples/champions/polyhedron_112v_220f_regtet_zerodeg3_r10_finite_z_certified.json) — **$V = 112$, $E = 330$, $F = 220$, $\min\deg = 4$**, **$Z_{\max}/D = 2.449 \times 10^{-10}$**, exact 4-cap congruence, 23,980 exact 3D half-spaces $< 0$, 266-bit `mpmath.iv` Z3 UNSAT (`wr = 0.3029`) + `60/60` 300-dps full closed 3D nets!
  - **Three Structural Obstructions Exposed:** Exact 2-piece Z3 proves forced 3-cycle caps (`54v`, `57v`) always leak via core-splitting paths $\gamma$ in Mode A/B/C; deleting splitter `s3` from $T_3$ (`93v` attempt) breaks multi-split immunity; and direct non-cap $A_4$ 3D search ($V = 16..76$) uncovers the **Random-Tree Illusion** (`0 / 10,000` Wilson survival at $V = 52, 76$ despite `60%–73%` Greedy DFS and `2.4%–19.3%` Steepest-Edge unfoldability!).

---

## Earlier Milestones (Rounds 4–9)

- **Round 9:** Zero-deg-3 vertex-count revolution via the **mirrored-`NS8` zero-`w_H2` hub** (`30v` cap [`cap_30v_3rim_zerodeg3.json`](examples/champions/cap_30v_3rim_zerodeg3.json), plus `94v` lens and `112v` regular tet upgraded to finite-height certification in R10); hand-holdable physical-3D champions at $Z/D = 1/8.33, d/D = 1/293.4, \theta_{\min} = 1.065^\circ$ ([`polyhedron_220v_436f_ns8_r9_physical_zm12_certified.json`](examples/champions/polyhedron_220v_436f_ns8_r9_physical_zm12_certified.json)) & fat-angle edge-only `F8` at $\theta_{\min} = 2.166^\circ$ ([`polyhedron_220v_436f_f8_r9_physical_certified.json`](examples/champions/polyhedron_220v_436f_f8_r9_physical_certified.json)) & tall domed `1/5.27` (superseded by R10 `1/5.13`); all-time closed 3D & open cap angle record **`151.8485°`** (`SNSF-Q86`, [`polyhedron_2116v_4228f_regtet_snsfq86_k16d6_151deg.json`](examples/champions/polyhedron_2116v_4228f_regtet_snsfq86_k16d6_151deg.json), 8,933,764 exact half-spaces $< 0$); and the Exact 3D Finite-Curvature Pocket-Wall & Planar Anti-Delaunay Stokes Theorems.
- **Round 8:** Macroscopic finite-height certification of both smallest closed lenses — `97v` zero-deg-3 at $H/D = 1/17,751$ ([`polyhedron_97v_190f_zerodeg3_r8_finite_z_certified.json`](examples/champions/polyhedron_97v_190f_zerodeg3_r8_finite_z_certified.json), within $1.33\times$ of its exact physical unfolding ceiling!) and `87v` overall at $H/D = 1.024 \times 10^{-12}$ ([`polyhedron_87v_170f_lens_r8_finite_z_certified.json`](examples/champions/polyhedron_87v_170f_lens_r8_finite_z_certified.json)) — plus sub-$165^\circ$ finite-height "One Ring" Flagship 2 ([`polyhedron_flagship2_93v_364v_sub165_certified.json`](examples/champions/polyhedron_flagship2_93v_364v_sub165_certified.json), $164.5905^\circ$, $Z_{\max}/D = 1/51.70$) & 1× printable `220v` Flagship 1B ($169.38^\circ$, $Z/D = 1/29.86$) / 1A ($167.84^\circ$); multi-rim open cap `MWF63` ([`cap_480v_99rim_6xmwf63_k15d6_151deg.json`](examples/champions/cap_480v_99rim_6xmwf63_k15d6_151deg.json), $151.9502^\circ$); and the $150.000^\circ$ Thales Disk + Polygon Angle-Sum Theorem.
- **Round 7:** First macroscopic finite-height 3D counterexamples ($Z_{\max}/D = 1/18.78$ and drawable $1/25.97$, superseded in R9/R10); ultra-spread 1× strictly convex champions reaching **$d_{\min}/D = 1/60.49$** (6-rim S8: [`cap_57v_6rim_s8_ultra_spread.json`](examples/champions/cap_57v_6rim_s8_ultra_spread.json)), **$1/101.12$** (3-rim equilateral flat-rim: [`cap_57v_3rim_s8_equil_spread.json`](examples/champions/cap_57v_3rim_s8_equil_spread.json)), **$\theta_{\min} = 2.5318^\circ$** ([`cap_57v_3rim_f8_max_thetamin.json`](examples/champions/cap_57v_3rim_f8_max_thetamin.json)), and first flat-rim 6-rim cap; diagonal-flipped `MWF31` (`154.06°`) & first sub-$160^\circ$ closed 3D polyhedron (`484v`, $158.34^\circ$).
- **Round 6:** Zero-splitter strictly convex pure-`edgeScore` caps ([`cap_54v_3rim_nosplitter_ns8_spread.json`](examples/champions/cap_54v_3rim_nosplitter_ns8_spread.json) at $54\text{v}, \min d_{\text{int}} = 4, d_{\min}/D = 1/396.0$ and [`cap_51v_6rim_nosplitter_barish7.json`](examples/champions/cap_51v_6rim_nosplitter_barish7.json) at $51\text{v}$); non-Barish abstract benchmarks (`42v` blind zero-deg-3, `22v` $1/49.8$ spread, `55v` Clamshell Open-Spiral); and four structural obstruction theorems.
- **Round 5:** Sub-100-vertex closed 3D lens polyhedra (`87v` & `97v`); two-point "One Ring" zero-deg-3 Pareto frontier; and plain 3-rim `158.33°` cap ([`cap_123v_3rim_158deg_zerodeg3.json`](examples/champions/cap_123v_3rim_158deg_zerodeg3.json)).
- **Round 4:** Smallest strictly convex 3-rim cap ([`cap_28v_3rim_stacked.json`](examples/champions/cap_28v_3rim_stacked.json), **28v / 51f**, purely stacked) and 3-digit pure-integer 2D grid champions ($\le 500$ for 3-rim, $\le 950$ for 6-rim).

---

## Master Record Holders

### Closed Strictly Convex 3D Polyhedra

| Record Category | File | $V$ | $E$ | $F$ | $\min\deg$ | Exact 3D Half-Spaces | $\theta_{\max}^{3\text{D}}$ | Height / Tactile / Spread | Max $P / Z$ bits |
| :--- | :--- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| **Smallest Closed 3D Polyhedron** (R8 Finite-Z Cert, 28v+62v lens) | [`polyhedron_87v_170f_lens_r8_finite_z_certified.json`](examples/champions/polyhedron_87v_170f_lens_r8_finite_z_certified.json) | **87** | 255 | **170** | 3 | 14,280 | $179.9974^\circ$ | **$H/D = 1.02\times 10^{-12}$** (265b `iv`) | 149 / 398 |
| **Smallest Zero-Deg-3 Closed 3D** (R10 Finite-Z Cert, 30v+67v lens) | [`polyhedron_94v_184f_zerodeg3_r10_finite_z_certified.json`](examples/champions/polyhedron_94v_184f_zerodeg3_r10_finite_z_certified.json) | **94** | 276 | **184** | **4** | 16,744 | $179.7856^\circ$ | **$H/D = 5.00\times 10^{-10}$** (266b `iv`, 5/5 Z3) | 92 / 435 |
| **Tallest Sub-100 Finite-Z Zero-Deg-3 Lens** (R8, 31v+69v lens) | [`polyhedron_97v_190f_zerodeg3_r8_finite_z_certified.json`](examples/champions/polyhedron_97v_190f_zerodeg3_r8_finite_z_certified.json) | **97** | 285 | **190** | **4** | 17,860 | $178.1699^\circ$ | **$H/D = 1/17,751$** (216b `iv`) | 53 / 160 |
| **Smallest Finite-Z True Regular Tet** (R10 Cert, $4\times 30\text{v}$) | [`polyhedron_112v_220f_regtet_zerodeg3_r10_finite_z_certified.json`](examples/champions/polyhedron_112v_220f_regtet_zerodeg3_r10_finite_z_certified.json) | **112** | 330 | **220** | **4** | 23,980 | $179.5000^\circ$ | **$Z_{\max}/D = 2.45\times 10^{-10}$** (266b `iv`) | 412 / 392 |
| **Tallest Finite-Height Certified 3D** (R10 Super-Dome, 1:1 STL) | [`polyhedron_220v_436f_ns8_r10_tall_superdome_certified.json`](examples/champions/polyhedron_220v_436f_ns8_r10_tall_superdome_certified.json) | 220 | 654 | 436 | **4** | 94,612 | $178.6080^\circ$ | **$Z_{\max}/D = 1/5.13$** ($2.002\times$ vol, $\Theta=31.7^\circ$) | 45 / 47 |
| **Tactile-Dihedral Champion** (R10, $55.3\times$ $\delta_{\min}$, 1:1 STL) | [`polyhedron_220v_436f_ns8_r10_tactile_dihedral_certified.json`](examples/champions/polyhedron_220v_436f_ns8_r10_tactile_dihedral_certified.json) | 220 | 654 | 436 | **4** | 94,612 | $176.0022^\circ$ | **$\delta_{\min}=1.53\text{e-}3^\circ$**, **$\kappa=10^{7.07}$**, $Z/D=1/8.33$ | 35 / 37 |
| **Tactile Fat-1× Edge-Only Zero-Deg-3** (R10, 0 Fans, 1:1 STL) | [`polyhedron_220v_436f_ns8_r10_tactile_fat1x_certified.json`](examples/champions/polyhedron_220v_436f_ns8_r10_tactile_fat1x_certified.json) | 220 | 654 | 436 | **4** | 94,612 | $174.6399^\circ$ | **$\delta_{\min}=5.36\text{e-}4^\circ$**, $d/D=1/313$, $\theta_{\min}=1.05^\circ$ | 35 / 37 |
| **Hand-Holdable Max-Spread Physical 3D** (R9, 1.613× Vol, 1:1 STL) | [`polyhedron_220v_436f_ns8_r9_physical_zm12_certified.json`](examples/champions/polyhedron_220v_436f_ns8_r9_physical_zm12_certified.json) | 220 | 654 | 436 | **4** | 94,612 | $174.5575^\circ$ | **$Z/D = 1/8.33$**, **$d/D = 1/293.4$**, **$\theta_{\min}=1.06^\circ$** | 29 / 31 |
| **Fat-Angle Pure Edge-Only Physical 3D** (R9 F8, 0 Fans, 1:1 STL) | [`polyhedron_220v_436f_f8_r9_physical_certified.json`](examples/champions/polyhedron_220v_436f_f8_r9_physical_certified.json) | 220 | 654 | 436 | 3 | 94,612 | $174.8303^\circ$ | **$Z/D = 1/13.52$**, $d/D = 1/425$, **$\theta_{\min}=2.17^\circ$** | 33 / 35 |
| **Lowest-Angle Finite-Height 3D** (R8 One Ring Flagship 2, 1:1 STL) | [`polyhedron_flagship2_93v_364v_sub165_certified.json`](examples/champions/polyhedron_flagship2_93v_364v_sub165_certified.json) | 364 | 1,086 | 724 | **4** | 261,364 | **$164.5905^\circ$** | **$Z_{\max}/D = 1/51.70$**, $d/D = 1/1803$ | 33 / 35 |
| **1× Printable Sub-170° Finite-Height 3D** (R8 Flagship 1B, 1:1 STL) | [`polyhedron_flagship1b_57v_220v_truescale169_certified.json`](examples/champions/polyhedron_flagship1b_57v_220v_truescale169_certified.json) | 220 | 654 | 436 | **4** | 94,612 | **$169.3847^\circ$** | **$Z_{\max}/D = 1/29.86$**, **$d/D = 1/660$** | 29 / 31 |
| **Compact Sub-168° Finite-Height 3D** (R8 Flagship 1A, 1:1 STL) | [`polyhedron_flagship1a_57v_220v_sub168_certified.json`](examples/champions/polyhedron_flagship1a_57v_220v_sub168_certified.json) | 220 | 654 | 436 | **4** | 94,612 | **$167.8440^\circ$** | **$Z_{\max}/D = 1/48.93$**, $d/D = 1/1430$ | 33 / 35 |
| **Lowest-Angle Closed 3D Overall** (R9, $4\times\text{SNSF-Q86}$ RegTet) | [`polyhedron_2116v_4228f_regtet_snsfq86_k16d6_151deg.json`](examples/champions/polyhedron_2116v_4228f_regtet_snsfq86_k16d6_151deg.json) | 2,116 | 6,342 | 4,228 | **4** | **8,933,764** | **$151.8485^\circ$** | flat cap **$151.8474^\circ$** ($\log_{10} = -30.66$) | 474 / 466 |
| **Compact Sub-154° Closed 3D** (R9, $4\times\text{SNSF-Q46}$ RegTet) | [`polyhedron_1156v_2308f_regtet_snsfq46_k8d2_153deg.json`](examples/champions/polyhedron_1156v_2308f_regtet_snsfq46_k8d2_153deg.json) | 1,156 | 3,462 | 2,308 | **4** | 2,661,124 | **$153.6047^\circ$** | $\log_{10}(d/D) = -16.56$ | 191 / 183 |
| **Highest 2D-Spread Shallow Tet** (4×57v tet) | [`polyhedron_220v_436f_drawable_tet.json`](examples/champions/polyhedron_220v_436f_drawable_tet.json) | 220 | 654 | 436 | 3 | 94,612 | $176.2256^\circ$ | top $d/D = 1/120.5$ ($-2.08$) | **14** / 274 |
| *Baseline: Barish (2026) 4×71v tet* | *(from [`r0_barish_71v_3rim.json`](examples/history/r0_barish_71v_3rim.json))* | *276* | *822* | *548* | *3* | — | *$180.0000^\circ$* | *$\log_{10}(d/D) = -34.82$* | *169 / 297* |

### 1:1 True-Scale 3D-Printable & Paper-Craft Models (`models/`)

All meshes below are exported directly from the rigorously certified exact rational 3D coordinates $Q_i \in \mathbb{Q}^3$ with **zero exaggeration in $x, y, z$** (scaled uniformly to a 100 mm edge / rim diameter), paired with pure raw-geometry hairline SVGs for laser-scoring / paper-craft:

| Model | STL | OBJ | Raw Hairline SVG | Certified Source JSON | Geometry |
| :--- | :---: | :---: | :---: | :--- | :--- |
| **R10 Tallest Super-Dome 220v RegTet (1:1, 2.002× Vol)** | [`STL`](models/polyhedron_220v_ns8_r10_tall_superdome_1to1_100mm.stl) | [`OBJ`](models/polyhedron_220v_ns8_r10_tall_superdome_1to1_100mm.obj) | — | [`polyhedron_220v_436f_ns8_r10_tall_superdome_certified.json`](examples/champions/polyhedron_220v_436f_ns8_r10_tall_superdome_certified.json) | $V=220, F=436, \min\deg=4$, **$Z_{\max}/D = 1/5.13$**, $\Theta_{\text{cap}} = 31.66^\circ$ |
| **R10 Tallest Super-Dome 57v Open Cap (1:1)** | [`STL`](models/cap_57v_ns8_r10_tall_superdome_1to1_100mm.stl) | [`OBJ`](models/cap_57v_ns8_r10_tall_superdome_1to1_100mm.obj) | [`SVG`](models/cap_57v_ns8_r10_tall_superdome_raw_hairline.svg) | [`cap_57v_ns8_r10_tall_superdome_certified.json`](examples/champions/cap_57v_ns8_r10_tall_superdome_certified.json) | $V=57, F=109, \min d_{\text{int}}=4$, **$Z_{\max}/D = 1/5.13$** |
| **R10 Tactile-Dihedral 220v RegTet (1:1, 55.3× $\delta_{\min}$)** | [`STL`](models/polyhedron_220v_ns8_r10_tactile_dihedral_1to1_100mm.stl) | [`OBJ`](models/polyhedron_220v_ns8_r10_tactile_dihedral_1to1_100mm.obj) | — | [`polyhedron_220v_436f_ns8_r10_tactile_dihedral_certified.json`](examples/champions/polyhedron_220v_436f_ns8_r10_tactile_dihedral_certified.json) | $V=220, F=436, \min\deg=4$, **$\delta_{\min}=1.53\text{e-}3^\circ$**, **$\kappa=10^{7.07}$** |
| **R10 Tactile-Dihedral 57v Open Cap (1:1)** | [`STL`](models/cap_57v_ns8_r10_tactile_dihedral_1to1_100mm.stl) | [`OBJ`](models/cap_57v_ns8_r10_tactile_dihedral_1to1_100mm.obj) | [`SVG`](models/cap_57v_ns8_r10_tactile_dihedral_raw_hairline.svg) | [`cap_57v_ns8_r10_tactile_dihedral_certified.json`](examples/champions/cap_57v_ns8_r10_tactile_dihedral_certified.json) | $V=57, F=109, \min d_{\text{int}}=4$, $Z/D=1/8.33$, $d/D=1/325.9$ |
| **R10 Tactile Fat-1× 220v RegTet (1:1, 0 Fans)** | [`STL`](models/polyhedron_220v_ns8_r10_tactile_fat1x_1to1_100mm.stl) | [`OBJ`](models/polyhedron_220v_ns8_r10_tactile_fat1x_1to1_100mm.obj) | — | [`polyhedron_220v_436f_ns8_r10_tactile_fat1x_certified.json`](examples/champions/polyhedron_220v_436f_ns8_r10_tactile_fat1x_certified.json) | $V=220, F=436, \min\deg=4$, $\theta_{\min}=1.05^\circ$, $d/D=1/313$, $\delta_{\min}=5.36\text{e-}4^\circ$ |
| **R10 Tactile Fat-1× 57v Open Cap (1:1)** | [`STL`](models/cap_57v_ns8_r10_tactile_fat1x_1to1_100mm.stl) | [`OBJ`](models/cap_57v_ns8_r10_tactile_fat1x_1to1_100mm.obj) | [`SVG`](models/cap_57v_ns8_r10_tactile_fat1x_raw_hairline.svg) | [`cap_57v_ns8_r10_tactile_fat1x_certified.json`](examples/champions/cap_57v_ns8_r10_tactile_fat1x_certified.json) | $V=57, F=109, \min d_{\text{int}}=4$, $\theta_{\min}=1.05^\circ$ (0 fans) |
| **R10 Certified 112v Zero-Deg-3 RegTet (1:1)** | [`STL`](models/polyhedron_112v_220f_regtet_zerodeg3_r10_finite_z_certified_1to1_100mm.stl) | [`OBJ`](models/polyhedron_112v_220f_regtet_zerodeg3_r10_finite_z_certified_1to1_100mm.obj) | — | [`polyhedron_112v_220f_regtet_zerodeg3_r10_finite_z_certified.json`](examples/champions/polyhedron_112v_220f_regtet_zerodeg3_r10_finite_z_certified.json) | $V=112, F=220, \min\deg=4$, $Z_{\max}/D = 2.45\times 10^{-10}$ (266b `iv`) |
| **R10 Certified 94v Zero-Deg-3 Lens (1:1)** | [`STL`](models/polyhedron_94v_184f_zerodeg3_r10_finite_z_certified_1to1_100mm.stl) | [`OBJ`](models/polyhedron_94v_184f_zerodeg3_r10_finite_z_certified_1to1_100mm.obj) | — | [`polyhedron_94v_184f_zerodeg3_r10_finite_z_certified.json`](examples/champions/polyhedron_94v_184f_zerodeg3_r10_finite_z_certified.json) | $V=94, F=184, \min\deg=4$, $H_{\text{total}}/D = 5.00\times 10^{-10}$ (5/5 Z3 `iv`) |
| **R9 Hand-Holdable Physical 220v RegTet (1:1)** | [`STL`](models/polyhedron_220v_ns8_r9_physical_zm12_1to1_100mm.stl) | [`OBJ`](models/polyhedron_220v_ns8_r9_physical_zm12_1to1_100mm.obj) | — | [`polyhedron_220v_436f_ns8_r9_physical_zm12_certified.json`](examples/champions/polyhedron_220v_436f_ns8_r9_physical_zm12_certified.json) | $V=220, F=436, \min\deg=4$, **$Z/D = 1/8.33$**, **$d/D = 1/293.4$**, **$\theta_{\min}=1.06^\circ$** |
| **R9 Hand-Holdable Physical 57v Cap (1:1)** | [`STL`](models/cap_57v_ns8_r9_physical_zm12_1to1_100mm.stl) | [`OBJ`](models/cap_57v_ns8_r9_physical_zm12_1to1_100mm.obj) | [`SVG`](models/cap_57v_ns8_r9_physical_zm12_raw_hairline.svg) | [`cap_57v_ns8_r9_physical_zm12_certified.json`](examples/champions/cap_57v_ns8_r9_physical_zm12_certified.json) | $V=57, F=109, \min d_{\text{int}}=4$, **$Z/D = 1/8.33$**, **$d/D = 1/293.4$** |
| **R9 Fat-Angle Edge-Only F8 220v RegTet (1:1)** | [`STL`](models/polyhedron_220v_f8_r9_physical_1to1_100mm.stl) | [`OBJ`](models/polyhedron_220v_f8_r9_physical_1to1_100mm.obj) | — | [`polyhedron_220v_436f_f8_r9_physical_certified.json`](examples/champions/polyhedron_220v_436f_f8_r9_physical_certified.json) | $V=220, F=436$, **$Z/D = 1/13.52$**, **$d/D = 1/425.1$**, **$\theta_{\min}=2.17^\circ$** (0 fans) |
| **R9 Fat-Angle Edge-Only F8 57v Cap (1:1)** | [`STL`](models/cap_57v_f8_r9_physical_1to1_100mm.stl) | [`OBJ`](models/cap_57v_f8_r9_physical_1to1_100mm.obj) | [`SVG`](models/cap_57v_f8_r9_physical_raw_hairline.svg) | [`cap_57v_f8_r9_physical_certified.json`](examples/champions/cap_57v_f8_r9_physical_certified.json) | $V=57, F=109$, **$Z/D = 1/13.52$**, **$\theta_{\min}=2.17^\circ$** |
| **R8 One Ring Sub-165° 364v Polyhedron (1:1)** | [`STL`](models/polyhedron_flagship2_93v_364v_sub165_truescale_1to1.stl) | [`OBJ`](models/polyhedron_flagship2_93v_364v_sub165_truescale_1to1.obj) | — | [`polyhedron_flagship2_93v_364v_sub165_certified.json`](examples/champions/polyhedron_flagship2_93v_364v_sub165_certified.json) | $V=364, F=724, \min\deg=4$, **$\theta_{\max}=164.59^\circ$**, $Z_{\max}/D = 1/51.7$ |
| **R8 One Ring Sub-165° 93v Open Cap (1:1)** | [`STL`](models/cap_flagship2_93v_364v_sub165_truescale_1to1.stl) | [`OBJ`](models/cap_flagship2_93v_364v_sub165_truescale_1to1.obj) | — | [`cap_flagship2_93v_364v_sub165_certified.json`](examples/champions/cap_flagship2_93v_364v_sub165_certified.json) | $V=93, F=181, \min d_{\text{int}}=4$, **$\theta_{\max}=164.59^\circ$**, $Z_{\max}/D = 1/51.7$ |
| **R8 One Ring 1× Sub-170° 220v Polyhedron (1:1)** | [`STL`](models/polyhedron_flagship1b_57v_220v_truescale169_truescale_1to1.stl) | [`OBJ`](models/polyhedron_flagship1b_57v_220v_truescale169_truescale_1to1.obj) | — | [`polyhedron_flagship1b_57v_220v_truescale169_certified.json`](examples/champions/polyhedron_flagship1b_57v_220v_truescale169_certified.json) | $V=220, F=436, \min\deg=4$, **$\theta_{\max}=169.38^\circ$**, $Z/D=1/29.9$, $d/D=1/660$ |
| **R8 One Ring Sub-168° 220v Polyhedron (1:1)** | [`STL`](models/polyhedron_flagship1a_57v_220v_sub168_truescale_1to1.stl) | [`OBJ`](models/polyhedron_flagship1a_57v_220v_sub168_truescale_1to1.obj) | — | [`polyhedron_flagship1a_57v_220v_sub168_certified.json`](examples/champions/polyhedron_flagship1a_57v_220v_sub168_certified.json) | $V=220, F=436, \min\deg=4$, **$\theta_{\max}=167.84^\circ$**, $Z_{\max}/D = 1/48.9$ |
| **R8 Certified 97v Zero-Deg-3 Lens (1:1)** | [`STL`](models/polyhedron_97v_190f_zerodeg3_r8_1to1_100mm.stl) | [`OBJ`](models/polyhedron_97v_190f_zerodeg3_r8_1to1_100mm.obj) | — | [`polyhedron_97v_190f_zerodeg3_r8_finite_z_certified.json`](examples/champions/polyhedron_97v_190f_zerodeg3_r8_finite_z_certified.json) | $V=97, F=190, \min\deg=4$, $H_{\text{total}}/D = 1/17,751$ |
| **R8 Certified 87v Smallest Lens (1:1)** | [`STL`](models/polyhedron_87v_170f_lens_r8_1to1_100mm.stl) | [`OBJ`](models/polyhedron_87v_170f_lens_r8_1to1_100mm.obj) | — | [`polyhedron_87v_170f_lens_r8_finite_z_certified.json`](examples/champions/polyhedron_87v_170f_lens_r8_finite_z_certified.json) | $V=87, F=170$, $H_{\text{total}}/D = 1.024\times 10^{-12}$ |
| *R9 Historical Tall Domed 220v & 57v (1/5.27)* | [`tet`](models/polyhedron_220v_ns8_r9_tall_domed_1to1_100mm.stl) · [`cap`](models/cap_57v_ns8_r9_tall_domed_1to1_100mm.stl) | [`tet`](models/polyhedron_220v_ns8_r9_tall_domed_1to1_100mm.obj) · [`cap`](models/cap_57v_ns8_r9_tall_domed_1to1_100mm.obj) | [`SVG`](models/cap_57v_ns8_r9_tall_domed_raw_hairline.svg) | [`r9_polyhedron_220v_...json`](examples/history/r9_polyhedron_220v_436f_ns8_tall_domed_certified.json) | *R9 baseline: $Z_{\max}/D = 1/5.27$ ($2.003\times$ vol)* |
| *R8 Historical 220v RegTet & 57v Cap (1/9.10)* | [`tet`](models/polyhedron_220v_436f_regular_tet_r8_1to1_100mm.stl) · [`cap`](models/cap_57v_ns8_r8_1to1_100mm.stl) | [`tet`](models/polyhedron_220v_436f_regular_tet_r8_1to1_100mm.obj) · [`cap`](models/cap_57v_ns8_r8_1to1_100mm.obj) | — | [`r8_polyhedron_220v_...json`](examples/history/r8_polyhedron_220v_436f_regular_tet_finite_z_certified.json) | *R8 baseline: $Z_{\max}/D = 1/9.10$, $d_{\min}/D = 1/546.7$* |
| *R7 Historical 220v Drawable / RegTet & Cap* | [`draw`](models/polyhedron_220v_drawable_tet_truescale_1to1.stl) · [`tet`](models/polyhedron_220v_regular_tet_truescale_1to1.stl) · [`cap`](models/cap_57v_finite_z_truescale_1to1.stl) | [`draw`](models/polyhedron_220v_drawable_tet_truescale_1to1.obj) · [`tet`](models/polyhedron_220v_regular_tet_truescale_1to1.obj) · [`cap`](models/cap_57v_finite_z_truescale_1to1.obj) | — | [`r7_polyhedron_220v_drawable...json`](examples/history/r7_polyhedron_220v_436f_drawable_tet_finite_z_certified.json) | *R7 baselines: $Z_{\max}/D = 1/25.97$ ($d/D=1/473$) & $1/18.78$* |

### Strictly Convex Open Caps

| Record Category | File | $V$ ($n_{\text{rim}}$) | $F$ | $\min d_{\text{int}}$ | Stacked? | $\theta_{\min}$ | $\theta_{\max}$ | $d_{\min}/D$ ($\log_{10}$) | $P / Z$ bits |
| :--- | :--- | ---: | ---: | ---: | :---: | ---: | ---: | ---: | ---: |
| **Smallest Strictly Convex 3-Rim Cap** | [`cap_28v_3rim_stacked.json`](examples/champions/cap_28v_3rim_stacked.json) | **28** (3) | **51** | 3 | **Yes** | $0.0000^\circ$ | $179.9942^\circ$ | $2.24\times 10^{-33}$ ($-32.65$) | 145 / 381 |
| **Smallest Zero-Deg-3 3-Rim Cap** (R9, zero-`w_H2` mirrored-NS8) | [`cap_30v_3rim_zerodeg3.json`](examples/champions/cap_30v_3rim_zerodeg3.json) | **30** (3) | **55** | **4** | No | $0.0000^\circ$ | $179.5000^\circ$ | $1.66\times 10^{-23}$ ($-22.78$) | 90 / 343 |
| **Smallest Zero-Splitter 6-Rim Cap** (Barish7, pure `edgeScore`) | [`cap_51v_6rim_nosplitter_barish7.json`](examples/champions/cap_51v_6rim_nosplitter_barish7.json) | **51** (6) | **94** | 3 | No | $0.0549^\circ$ | $179.4237^\circ$ | $1/483.1$ ($-2.68$) | 11 / 30 |
| **Smallest Zero-Splitter Zero-Deg-3 Cap** (3-Rim NS8) | [`cap_54v_3rim_nosplitter_ns8_spread.json`](examples/champions/cap_54v_3rim_nosplitter_ns8_spread.json) | **54** (3) | **103** | **4** | No | $0.2640^\circ$ | $179.4493^\circ$ | $1/396.0$ ($-2.60$) | **10 / 24** |
| **Tallest Finite-Height Certified Cap** (R10, $Z_{\max}/D = 1/5.13$) | [`cap_57v_ns8_r10_tall_superdome_certified.json`](examples/champions/cap_57v_ns8_r10_tall_superdome_certified.json) | 57 (3) | 109 | **4** | No | $0.1596^\circ$ | $178.6080^\circ$ | $1/2174$ ($-3.34$) | 30 / 45 |
| **Tactile-Dihedral Finite-Height Cap** (R10, $55.3\times$ $\delta_{\min}$) | [`cap_57v_ns8_r10_tactile_dihedral_certified.json`](examples/champions/cap_57v_ns8_r10_tactile_dihedral_certified.json) | 57 (3) | 109 | **4** | No | $0.7787^\circ$ | $176.0022^\circ$ | **$1/325.9$ ($-2.51$)** | 35 / 35 |
| **Tactile Fat-1× Edge-Only Cap** (R10, 0 Fans, $19.4\times$ $\delta_{\min}$) | [`cap_57v_ns8_r10_tactile_fat1x_certified.json`](examples/champions/cap_57v_ns8_r10_tactile_fat1x_certified.json) | 57 (3) | 109 | **4** | No | **$1.0456^\circ$** | $174.6399^\circ$ | **$1/312.8$ ($-2.50$)** | 35 / 35 |
| **Hand-Holdable Max-Spread Finite-Height Cap** (R9, $Z/D = 1/8.33$) | [`cap_57v_ns8_r9_physical_zm12_certified.json`](examples/champions/cap_57v_ns8_r9_physical_zm12_certified.json) | 57 (3) | 109 | **4** | No | **$1.0649^\circ$** | $174.5575^\circ$ | **$1/293.4$ ($-2.47$)** | 25 / 29 |
| **Fat-Angle Pure Edge-Only Finite-Height Cap** (R9 F8, $Z/D = 1/13.52$) | [`cap_57v_f8_r9_physical_certified.json`](examples/champions/cap_57v_f8_r9_physical_certified.json) | 57 (3) | 109 | 3 | No | **$2.1665^\circ$** | $174.8303^\circ$ | **$1/425.1$ ($-2.64$)** | 25 / 33 |
| **Lowest-Angle Finite-Height Cap** (R8 Flagship 2, $Z_{\max}/D = 1/51.70$) | [`cap_flagship2_93v_364v_sub165_certified.json`](examples/champions/cap_flagship2_93v_364v_sub165_certified.json) | 93 (3) | 181 | **4** | No | $0.2554^\circ$ | **$164.5905^\circ$** | $1/1803.6$ ($-3.26$) | 25 / 33 |
| **1× Printable Sub-170° Finite-Height Cap** (R8 Flagship 1B, $Z/D=1/29.86$) | [`cap_flagship1b_57v_220v_truescale169_certified.json`](examples/champions/cap_flagship1b_57v_220v_truescale169_certified.json) | 57 (3) | 109 | **4** | No | $0.5110^\circ$ | **$169.3847^\circ$** | $1/660.6$ ($-2.82$) | 23 / 29 |
| **Compact Sub-168° Finite-Height Cap** (R8 Flagship 1A, $Z/D=1/48.93$) | [`cap_flagship1a_57v_220v_sub168_certified.json`](examples/champions/cap_flagship1a_57v_220v_sub168_certified.json) | 57 (3) | 109 | **4** | No | $0.2238^\circ$ | **$167.8440^\circ$** | $1/1430.7$ ($-3.16$) | 23 / 33 |
| **Lowest Max Angle Multi-Rim Cap** (R8, 99-Rim, $6\times\text{MWF63}$; see R9 3-Rim `SNSF-Q86` at $151.847^\circ$!) | [`cap_480v_99rim_6xmwf63_k15d6_151deg.json`](examples/champions/cap_480v_99rim_6xmwf63_k15d6_151deg.json) | 480 (99) | 859 | **4** | No | $0.0000^\circ$ | **$151.9502^\circ$** | $6.93\times 10^{-28}$ ($-27.16$) | 200 / 667 |
| **Compact Sub-154° MWF Cap** (R8, 63-Rim, $6\times\text{MWF39}$, $k=9, d=3$) | [`cap_300v_63rim_6xmwf39_k9d3_153deg.json`](examples/champions/cap_300v_63rim_6xmwf39_k9d3_153deg.json) | 300 (63) | 535 | **4** | No | $0.0000^\circ$ | **$153.2286^\circ$** | $1.92\times 10^{-17}$ ($-16.72$) | 100 / 409 |
| **Compact Plain 3-Rim Low-Angle** ($6\times\text{NS18}$, $k=3$) | [`cap_123v_3rim_158deg_zerodeg3.json`](examples/champions/cap_123v_3rim_158deg_zerodeg3.json) | 123 (3) | 241 | **4** | No | $0.0055^\circ$ | **$158.3342^\circ$** | $1.03\times 10^{-8}$ ($-7.99$) | 34 / 44 |
| **Compact Sub-162° Plain 3-Rim** ($6\times\text{NS13}$, $k=2$) | [`cap_93v_3rim_161deg_zerodeg3.json`](examples/champions/cap_93v_3rim_161deg_zerodeg3.json) | 93 (3) | 181 | **4** | No | $0.0251^\circ$ | $161.1727^\circ$ | $1.14\times 10^{-6}$ ($-5.94$) | 27 / 37 |
| **1× True-Scale Sub-170° Zero-Deg-3** (Shallow One Ring Drawable) | [`cap_57v_3rim_one_ring_truescale_170deg.json`](examples/champions/cap_57v_3rim_one_ring_truescale_170deg.json) | 57 (3) | 109 | **4** | No | $0.4897^\circ$ | **$169.9793^\circ$** | $1/595.0$ ($-2.77$) | **11 / 14** |
| **Overall Most Spread-Out Cap** (R7, 6-Rim S8) | [`cap_57v_6rim_s8_ultra_spread.json`](examples/champions/cap_57v_6rim_s8_ultra_spread.json) | 57 (6) | 106 | 3 | No | $0.9573^\circ$ | $177.6707^\circ$ | **$1/60.49$ ($-1.78$)** | 31 / 38 |
| **Most Spread-Out 3-Rim Cap** (R7, Equilateral Flat-Rim S8) | [`cap_57v_3rim_s8_equil_spread.json`](examples/champions/cap_57v_3rim_s8_equil_spread.json) | 57 (3) | 109 | 3 | No | $0.8925^\circ$ | $177.8262^\circ$ | **$1/101.12$ ($-2.00$)** | 25 / 40 |
| **Most Spread-Out Zero-Deg-3 6-Rim Cap** (R7, NS8, Int $P$) | [`cap_57v_6rim_ns8_zerodeg3_spread.json`](examples/champions/cap_57v_6rim_ns8_zerodeg3_spread.json) | 57 (6) | 106 | **4** | No | $0.3288^\circ$ | $179.1170^\circ$ | **$1/75.44$ ($-1.88$)** | **1 (int)** / 33 |
| **Most Spread-Out Zero-Deg-3 3-Rim Cap** (R7, NS8 Flat-Rim) | [`cap_57v_3rim_ns8_zerodeg3_spread.json`](examples/champions/cap_57v_3rim_ns8_zerodeg3_spread.json) | 57 (3) | 109 | **4** | No | $0.6790^\circ$ | $177.8865^\circ$ | **$1/181.37$ ($-2.26$)** | 31 / 41 |
| **Low-Obtuseness Drawable Zero-Deg-3 Cap** (R7, NS8, Int $P$) | [`cap_57v_3rim_ns8_zerodeg3_lowobtuse.json`](examples/champions/cap_57v_3rim_ns8_zerodeg3_lowobtuse.json) | 57 (3) | 109 | **4** | No | $1.3604^\circ$ | **$173.2016^\circ$** | $1/276.6$ ($-2.44$) | **1 (int)** / 38 |
| **Largest Minimum Angle $\theta_{\min}$** (R7, F8, Int $P$) | [`cap_57v_3rim_f8_max_thetamin.json`](examples/champions/cap_57v_3rim_f8_max_thetamin.json) | 57 (3) | 109 | 3 | No | **$2.5318^\circ$** | $174.7589^\circ$ | $1/511.5$ ($-2.71$) | **1 (int)** / 28 |
| **Best Joint Spread + $\theta_{\min}$ 6-Rim** (R7, F8, Int $P$) | [`cap_57v_6rim_f8_joint_spread.json`](examples/champions/cap_57v_6rim_f8_joint_spread.json) | 57 (6) | 106 | 3 | No | **$2.2193^\circ$** | $175.2761^\circ$ | **$1/258.3$ ($-2.41$)** | **1 (int)** / 29 |
| **First 100% Flat-Rim 6-Rim Cap** (R7, $Z_{\text{rim}} = 0$, S8) | [`cap_57v_6rim_s8_flatrim.json`](examples/champions/cap_57v_6rim_s8_flatrim.json) | 57 (6) | 106 | 3 | No | $1.4921^\circ$ | $176.3229^\circ$ | $1/181.3$ ($-2.26$) | 41 / 41 |
| **Smallest 3-Digit Integer Grid** (3-Rim, $\le 500$) | [`cap_57v_3rim_drawable_3digit_int.json`](examples/champions/cap_57v_3rim_drawable_3digit_int.json) | 57 (3) | 109 | 3 | No | $0.5667^\circ$ | $178.0908^\circ$ | $1/240.2$ ($-2.38$) | **1 (int)** / 27 |
| **Smallest 3-Digit Integer Grid** (6-Rim, $\le 950$) | [`cap_57v_6rim_drawable_3digit_int.json`](examples/champions/cap_57v_6rim_drawable_3digit_int.json) | 57 (6) | 106 | 3 | No | $0.0757^\circ$ | $179.8428^\circ$ | $1/77.6$ ($-1.89$) | **1 (int)** / 27 |
| *Baseline: Barish (2026) 3-Rim Cap* | [`r0_barish_71v_3rim.json`](examples/history/r0_barish_71v_3rim.json) | *71 (3)* | *137* | *3* | *Yes* | *$0.0000^\circ$* | *$180.0000^\circ$* | *$1.52\times 10^{-35}$ ($-34.82$)* | *169 / 297* |

### Abstract Benchmarks (Abstract Curvature Weights — Non-Lifted)

> **Note:** The caps below use **abstract positive curvature weights $\kappa_z > 0$** rather than curvatures induced by a concave height lift $Z$ (they are *not* strictly convex 3D polyhedral caps, though the 55v Clamshell Open-Spiral triangulation is independently verified to be flat-rim strictly concave-liftable). Round 9's **Planar Anti-Delaunay Stokes Theorem** and Round 10's **3D Spherical-Gauss-Map Obstruction + General Mode B Dichotomy Theorems** quantify the 5.2–10 order-of-magnitude impossibility gap preventing strictly convex lifting of `abstract_cap_63v_9rim_140deg.json` at both $s \to 0^+$ and finite 3D height.

| Benchmark Category | File | $V$ ($n_{\text{rim}}$) | $F$ | $\min d_{\text{int}}$ | Z3 Mode | $\theta_{\min}$ | $\theta_{\max}$ | $d_{\min}/D$ ($\log_{10}$) | $P$ bits |
| :--- | :--- | ---: | ---: | ---: | :---: | ---: | ---: | ---: | ---: |
| **Widest True-Scale `22v` Zero-Deg-3 Cap** (7.5× wider than R2) | [`abstract_cap_22v_4rim_spread_deg4.json`](examples/champions/abstract_cap_22v_4rim_spread_deg4.json) | **22** (4) | **38** | **4** | Mode B | $0.0317^\circ$ | $179.6091^\circ$ | **$1/49.8$ ($-1.70$)** | 14 |
| **100% Blind-Discovered Zero-Deg-3 3-Rim Cap** (Zero Barish Pockets) | [`abstract_cap_42v_3rim_blind_deg4.json`](examples/champions/abstract_cap_42v_3rim_blind_deg4.json) | **42** (3) | **79** | **4** | Mode B | $0.7777^\circ$ | $174.9207^\circ$ | **$1/153.3$ ($-2.19$)** | 14 |
| **Pocket-Free Clamshell Open-Spiral** (Flat-Rim Concave-Liftable Triangulation, Abstract Peak Weights) | [`abstract_cap_55v_4rim_clamshell_spiral.json`](examples/champions/abstract_cap_55v_4rim_clamshell_spiral.json) | 55 (4) | 104 | 3 | Mode B | **$1.0081^\circ$** | **$169.8937^\circ$** | $1/549.8$ ($-2.74$) | 14 |
| **Lowest Max Angle Overall (Abstract)** | [`abstract_cap_63v_9rim_140deg.json`](examples/champions/abstract_cap_63v_9rim_140deg.json) | 63 (9) | 115 | **4** | Mode A | $0.0017^\circ$ | **$140.2505^\circ$** | $1.10\times 10^{-9}$ ($-8.96$) | 20 |

---

## Flagship Visualizations

### 1. Round 10 Super-Dome (`Z_max/D = 1/5.13`) & `55.3×` Tactile-Dihedral Champions
True 1:1 scale evolution (zero vertical exaggeration) from Barish (2026) through Round 10's Super-Dome ($Z_{\max}/D = 0.19500 = 1/5.13$, $2.0023\times$ flat tet volume, $\Theta_{\text{cap}} = 31.66^\circ$), alongside the $55.3\times$ tactile dihedral-bend lift ($\delta_{\min} = 1.526 \times 10^{-3\circ}$, $\kappa_{\text{ratio}} = 10^{7.07}$):

![Round 10 1:1 True-Scale Super-Dome Evolution](figures/r10_evolution_1to1.png)
*(Vector version: [`figures/r10_evolution_1to1.svg`](figures/r10_evolution_1to1.svg))*

![Round 10 Tactile-Dihedral Heatmap and Curvature Collapse](figures/r10_dihedral_heatmap.png)
*(Vector version: [`figures/r10_dihedral_heatmap.svg`](figures/r10_dihedral_heatmap.svg))*

| R10 Tallest Super-Dome 220v ($Z/D = 1/5.13$, $2.002\times$ Vol) | R10 Tactile-Dihedral 220v ($\delta_{\min} = 1.53\text{e-}3^\circ$, $\kappa=10^{7.07}$) |
| :---: | :---: |
| ![R10 Tall Super-Dome 220v Polyhedron](figures/r10_tall_superdome_polyhedron_220v_3d.png) | ![R10 Tactile-Dihedral 220v Polyhedron](figures/r10_tactile_dihedral_polyhedron_220v_3d.png) |
| [`SVG`](figures/r10_tall_superdome_polyhedron_220v_3d.svg) · [`JSON`](examples/champions/polyhedron_220v_436f_ns8_r10_tall_superdome_certified.json) · [`STL`](models/polyhedron_220v_ns8_r10_tall_superdome_1to1_100mm.stl) | [`SVG`](figures/r10_tactile_dihedral_polyhedron_220v_3d.svg) · [`JSON`](examples/champions/polyhedron_220v_436f_ns8_r10_tactile_dihedral_certified.json) · [`STL`](models/polyhedron_220v_ns8_r10_tactile_dihedral_1to1_100mm.stl) |

### 2. Round 10 Finite-Height Certified `94v` Lens & `112v` Regular Tetrahedron (+ Non-Cap & 3-Cycle Analysis)

![R10 Finite-Z Certified 112v Regular Tetrahedron](figures/r10_112v_regtet_certified.png)
*(Vector version: [`figures/r10_112v_regtet_certified.svg`](figures/r10_112v_regtet_certified.svg) · [`JSON`](examples/champions/polyhedron_112v_220f_regtet_zerodeg3_r10_finite_z_certified.json) · [`STL`](models/polyhedron_112v_220f_regtet_zerodeg3_r10_finite_z_certified_1to1_100mm.stl))*

![R10 Finite-Z Certified 94v Zero-Deg-3 Closed Lens](figures/r10_94v_zerodeg3_certified.png)
*(Vector version: [`figures/r10_94v_zerodeg3_certified.svg`](figures/r10_94v_zerodeg3_certified.svg) · [`JSON`](examples/champions/polyhedron_94v_184f_zerodeg3_r10_finite_z_certified.json) · [`STL`](models/polyhedron_94v_184f_zerodeg3_r10_finite_z_certified_1to1_100mm.stl))*

![R10 Non-Cap Random-Tree Illusion and 3-Cycle 2-Piece Escape](figures/r10_noncap_search_and_3cycle.png)
*(Vector version: [`figures/r10_noncap_search_and_3cycle.svg`](figures/r10_noncap_search_and_3cycle.svg))*

### 3. Sealing the `150.000°` Barrier (Round 10 Track 2) & `151.848°` Closed 3D Record (`SNSF-Q86`)

![R10 3D Spherical-Gauss-Map Anti-Delaunay Obstruction & Disjoint Collision Anatomy](figures/r10_macro3d_nonlocal_barrier.png)
*(Vector version: [`figures/r10_macro3d_nonlocal_barrier.svg`](figures/r10_macro3d_nonlocal_barrier.svg))*

![R10 General Mode B Dichotomy & Adversarial CEGAR Audit](figures/r10_modeB_and_cegar3d_audit.png)
*(Vector version: [`figures/r10_modeB_and_cegar3d_audit.svg`](figures/r10_modeB_and_cegar3d_audit.svg))*

![R9 SNSF-Q86 2116v Closed 3D 151.848 deg Record](figures/r9_regtet_snsfq86_2116v_151deg.png)
*(Vector version: [`figures/r9_regtet_snsfq86_2116v_151deg.svg`](figures/r9_regtet_snsfq86_2116v_151deg.svg) · [`JSON`](examples/champions/polyhedron_2116v_4228f_regtet_snsfq86_k16d6_151deg.json))*

### 4. Earlier Flagship Galleries (Round 9 Physical/30v, Round 8 Certified Lenses & Sub-165° One Ring, Round 7 Ultra-Spread)

| R9 Max-Spread Physical 220v ($1/8.33, d/D=1/293, \theta_{\min}=1.06^\circ$) | R9 Fat-Angle Edge-Only F8 220v ($1/13.52, \theta_{\min}=2.17^\circ$) |
| :---: | :---: |
| ![R9 Physical zm12 220v Polyhedron](figures/r9_physical_zm12_polyhedron_220v_3d.png) | ![R9 Physical F8 220v Polyhedron](figures/r9_physical_f8_polyhedron_220v_3d.png) |
| [`SVG`](figures/r9_physical_zm12_polyhedron_220v_3d.svg) · [`JSON`](examples/champions/polyhedron_220v_436f_ns8_r9_physical_zm12_certified.json) · [`STL`](models/polyhedron_220v_ns8_r9_physical_zm12_1to1_100mm.stl) | [`SVG`](figures/r9_physical_f8_polyhedron_220v_3d.svg) · [`JSON`](examples/champions/polyhedron_220v_436f_f8_r9_physical_certified.json) · [`STL`](models/polyhedron_220v_f8_r9_physical_1to1_100mm.stl) |

| R9 Zero-`w_H2` `30v` Cap ($\min d_{\text{int}} = 4$) | Smallest `28v / 51f` Purely Stacked Cap |
| :---: | :---: |
| ![R9 30v Zero-Deg-3 Cap](figures/r9_cap_30v_zerodeg3.png) | ![28-Vertex Purely Stacked 3-Rim Cap](figures/cap_28v_3rim_stacked.png) |
| [`SVG`](figures/r9_cap_30v_zerodeg3.svg) · [`JSON`](examples/champions/cap_30v_3rim_zerodeg3.json) | [`SVG`](figures/cap_28v_3rim_stacked.svg) · [`JSON`](examples/champions/cap_28v_3rim_stacked.json) |

| R8 Certified `97v` Zero-Deg-3 Lens ($H/D = 1/17,751$, ALL 5 Z3 `iv`) | R8 Certified `87v` Smallest Lens ($H/D = 1.02\times 10^{-12}$, ALL 5 Z3 `iv`) |
| :---: | :---: |
| ![R8 Certified 97v Zero-Deg-3 Lens](figures/r8_lens_97v_zerodeg3_certified.png) | ![R8 Certified 87v Smallest Lens](figures/r8_lens_87v_certified.png) |
| [`SVG`](figures/r8_lens_97v_zerodeg3_certified.svg) · [`JSON`](examples/champions/polyhedron_97v_190f_zerodeg3_r8_finite_z_certified.json) · [`STL`](models/polyhedron_97v_190f_zerodeg3_r8_1to1_100mm.stl) | [`SVG`](figures/r8_lens_87v_certified.svg) · [`JSON`](examples/champions/polyhedron_87v_170f_lens_r8_finite_z_certified.json) · [`STL`](models/polyhedron_87v_170f_lens_r8_1to1_100mm.stl) |

| R8 One Ring Flagship 2: $164.5905^\circ$ (`364v / 724f`, $Z_{\max}/D = 1/51.70$) | R8 One Ring Flagship 1B: $169.3847^\circ$ (`220v / 436f`, $Z/D = 1/29.86$) |
| :---: | :---: |
| ![R8 One Ring Flagship 2 Sub-165 deg](figures/r8_onering_flagship2_93v_sub165.png) | ![R8 One Ring Flagship 1B 169 deg](figures/r8_onering_flagship1b_57v_169deg.png) |
| [`SVG`](figures/r8_onering_flagship2_93v_sub165.svg) · [`JSON`](examples/champions/polyhedron_flagship2_93v_364v_sub165_certified.json) · [`STL`](models/polyhedron_flagship2_93v_364v_sub165_truescale_1to1.stl) | [`SVG`](figures/r8_onering_flagship1b_57v_169deg.svg) · [`JSON`](examples/champions/polyhedron_flagship1b_57v_220v_truescale169_certified.json) · [`STL`](models/polyhedron_flagship1b_57v_220v_truescale169_truescale_1to1.stl) |

![Round 7 Ultra-Spread 1x Champions Gallery](figures/r7_ultra_spread_gallery_1x.png)
*(Vector version: [`figures/r7_ultra_spread_gallery_1x.svg`](figures/r7_ultra_spread_gallery_1x.svg))*

---

## Independent Verification

[`verify/verify_all.py`](verify/verify_all.py) is completely standalone and performs
**100% exact Python `fractions.Fraction` / arbitrary-precision LCM integer arithmetic**
(zero float64 screening). For macroscopic finite-height 3D proofs,
[`verify/verify_r10_superdome.py`](verify/verify_r10_superdome.py),
[`verify/audit_r10_noncap_small_v.py`](verify/audit_r10_noncap_small_v.py),
[`verify/verify_r9_physical.py`](verify/verify_r9_physical.py),
[`verify/verify_r8_finite_z.py`](verify/verify_r8_finite_z.py),
[`verify/verify_onering_standalone.py`](verify/verify_onering_standalone.py), and
[`verify/verify_finite_z_standalone.py`](verify/verify_finite_z_standalone.py) perform
200-to-266-bit outward-rounded `mpmath.iv` Z3 CEGAR certification plus independent
high-precision exact 3D unfolding cross-checks.

### Quick Verification (stdlib only — ~128 seconds for all 89 JSONs)
Verifies manifold topology (Euler characteristic), strict CCW orientation, all
$F(V - 3)$ exact global strict concavity inequalities (including all 558,096 planar
concavity pairs of `SNSF-Q86` and 409,743 pairs of `MWF63`), all $F(V - 3)$ exact
3D strict half-space inequalities (including all **8,933,764** half-spaces of the
`2,116v` `SNSF-Q86` polyhedron and exact 4-cap $A_4/T_d$ congruence), positive exact
Gaussian curvatures $\kappa_z > 0$, and reproduces [`catalog.json`](catalog.json):

```bash
python verify/verify_all.py --quick
python verify/verify_all.py --quick --write-catalog catalog.json
```

### Full Exact-Fraction Z3 Verification (stdlib + `z3-solver`)
Additionally proves via exact-`Fraction` Z3 CEGAR that **zero** rim-rooted spanning
cut forests survive first-order overlap witnesses:

```bash
pip install z3-solver

# Verify flagship asymptotic champions (including Round 9 30v zero-deg-3 cap in ~2.7s!)
python verify/verify_all.py --full examples/champions/cap_30v_3rim_zerodeg3.json
python verify/verify_all.py --full examples/champions/cap_28v_3rim_stacked.json
python verify/verify_all.py --full examples/champions/cap_57v_6rim_s8_ultra_spread.json
python verify/verify_all.py --full examples/champions/cap_57v_3rim_s8_equil_spread.json
python verify/verify_all.py --full examples/champions/cap_54v_3rim_nosplitter_ns8_spread.json
```

### Macroscopic Finite-Height 200-to-266-Bit `mpmath.iv` Verification (`mpmath` + `numpy` + `z3-solver`)
Verifies exact 3D half-spaces, exact cap congruence / cap-to-3D matching, global
outward-rounded `mpmath.iv` Z3 CEGAR UNSAT directly at finite 3D coordinates
$Q_i \in \mathbb{Q}^3$, and 60/60+ independent high-precision exact 3D triangle-by-triangle
unfolding cross-checks:

```bash
pip install mpmath numpy z3-solver

# Round 10 Track 1: Super-Dome (1/5.13) & 55.3x Tactile Dihedral Champions (~74–84s each!)
python verify/verify_r10_superdome.py examples/champions/polyhedron_220v_436f_ns8_r10_tall_superdome_certified.json
python verify/verify_r10_superdome.py examples/champions/polyhedron_220v_436f_ns8_r10_tactile_dihedral_certified.json
python verify/verify_r10_superdome.py examples/champions/polyhedron_220v_436f_ns8_r10_tactile_fat1x_certified.json

# Round 10 Track 3: Finite-Z Certified 112v RegTet (~34s) & 94v Zero-Deg-3 Lens (266-bit iv + 60/60 300-dps!)
python verify/audit_r10_noncap_small_v.py examples/champions/polyhedron_112v_220f_regtet_zerodeg3_r10_finite_z_certified.json
python verify/audit_r10_noncap_small_v.py examples/champions/polyhedron_94v_184f_zerodeg3_r10_finite_z_certified.json

# Round 9 Track 2: Max-Spread Hand-Holdable & Fat-Angle F8 Champions
python verify/verify_r9_physical.py examples/champions/polyhedron_220v_436f_f8_r9_physical_certified.json
python verify/verify_r9_physical.py examples/champions/polyhedron_220v_436f_ns8_r9_physical_zm12_certified.json

# Round 8 Track 1 & Track 3: Certified 97v/87v Lenses & Sub-165° "One Ring" Flagships
python verify/verify_r8_finite_z.py examples/champions/polyhedron_97v_190f_zerodeg3_r8_finite_z_certified.json
python verify/verify_r8_finite_z.py examples/champions/polyhedron_87v_170f_lens_r8_finite_z_certified.json
python verify/verify_onering_standalone.py examples/champions/polyhedron_flagship2_93v_364v_sub165_certified.json
```

---

## Repository Layout

```text
.
├── README.md                    # Overview, Master Record Holders, figures, verification guide
├── catalog.json                 # Auto-generated exact metrics table for all 89 verified JSONs
├── docs/
│   └── PROGRESSION.md           # Research chronicle (Rounds 0–10) + structural & obstruction theorems
├── models/                      # 1:1 true-scale 3D-printable STL/OBJ meshes & raw hairline paper-craft SVGs
│   ├── polyhedron_220v_ns8_r10_tall_superdome_1to1_100mm.{stl,obj}
│   ├── cap_57v_ns8_r10_tall_superdome_1to1_100mm.{stl,obj} + _raw_hairline.svg
│   ├── polyhedron_220v_ns8_r10_tactile_dihedral_1to1_100mm.{stl,obj}
│   ├── cap_57v_ns8_r10_tactile_dihedral_1to1_100mm.{stl,obj} + _raw_hairline.svg
│   ├── polyhedron_220v_ns8_r10_tactile_fat1x_1to1_100mm.{stl,obj}
│   ├── cap_57v_ns8_r10_tactile_fat1x_1to1_100mm.{stl,obj} + _raw_hairline.svg
│   ├── polyhedron_{94v_184f,112v_220f}_*_r10_finite_z_certified_1to1_100mm.{stl,obj}
│   ├── polyhedron_220v_{ns8_r9_physical_zm12,f8_r9_physical}_1to1_100mm.{stl,obj}
│   ├── polyhedron_flagship{1a,1b,2}_*_truescale_1to1.{stl,obj}
│   └── ... (50 STL/OBJ meshes + 6 raw hairline SVGs)
├── verify/
│   ├── verify_all.py                    # Standalone 100% exact-Fraction + Z3 verifier (--quick / --full)
│   ├── verify_r10_superdome.py          # Round 10 216-bit mpmath.iv verifier (1/5.13 Super-Dome & 55x Tactile)
│   ├── audit_r10_noncap_small_v.py      # Round 10 266-bit mpmath.iv + 300-dps closed-3D auditor (94v & 112v)
│   ├── verify_r9_physical.py            # Round 9 216-bit mpmath.iv verifier (1/8.33 physical, 1/13.52 F8)
│   ├── verify_r8_finite_z.py            # Round 8 216/265-bit mpmath.iv verifier (97v/87v lenses + 1/9.10 baseline)
│   ├── certify_onering_iv.py            # Round 8 Anti-Wrapping Adaptive Edge-Crossing 200-bit iv certifier
│   ├── verify_onering_standalone.py     # Standalone verifier for Round 8 One Ring 220v/364v flagships
│   ├── certify_finite_s_v2.py           # Round 7 200-bit outward-rounded mpmath.iv finite-height certifier
│   └── verify_finite_z_standalone.py    # Round 7 standalone finite-height verifier
├── examples/
│   ├── champions/               # 46 flagship verified record holders (convex caps, closed 3D, finite-z, abstract)
│   └── history/                 # 43 verified historical stepping stones (Rounds 0–9)
└── figures/
    ├── render_figures.py        # Reproduces cap_28v_3rim_stacked and progression_pareto
    ├── progression_pareto.{png,svg}
    ├── r10_evolution_1to1.{png,svg}
    ├── r10_dihedral_heatmap.{png,svg}
    ├── r10_tall_superdome_polyhedron_220v_3d.{png,svg}
    ├── r10_tactile_dihedral_polyhedron_220v_3d.{png,svg}
    ├── r10_macro3d_nonlocal_barrier.{png,svg}
    ├── r10_modeB_and_cegar3d_audit.{png,svg}
    ├── r10_112v_regtet_certified.{png,svg}
    ├── r10_94v_zerodeg3_certified.{png,svg}
    ├── r10_noncap_search_and_3cycle.{png,svg}
    └── ... (46 matched .png + .svg publication figure pairs in total)
```

For the full round-by-round research chronicle, historical stepping stones, and
structural minimality/obstruction theorems (Rounds 0–10, including the Round 10
**3D Spherical-Gauss-Map Anti-Delaunay Obstruction Theorem**, **General Mode B
Dichotomy & 4-Line Acute-Cap Theorem**, **`3 → 0` Shielding Obstruction** on `60v`,
**Theorem 4 Euler-Tour Unfolding** on `HEX6 111v`, **Quadratic Coupling Law** for
$\delta_{\min}$, **3-Cycle `C_-` Escape**, **`s3` Necessity**, and the **Random-Tree
Illusion** on direct non-cap 3D hulls), see [`docs/PROGRESSION.md`](docs/PROGRESSION.md).
