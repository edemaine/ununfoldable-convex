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
3D and closed-polyhedron certificates, [`verify/verify_r12_superdome.py`](verify/verify_r12_superdome.py),
[`verify/verify_pent5_dichotomy.py`](verify/verify_pent5_dichotomy.py),
[`verify/audit_r12_finite_z_87_104.py`](verify/audit_r12_finite_z_87_104.py),
[`verify/verify_r11_superdome.py`](verify/verify_r11_superdome.py),
[`verify/verify_r11_tactile.py`](verify/verify_r11_tactile.py),
[`verify/audit_r11_coupled.py`](verify/audit_r11_coupled.py),
[`verify/verify_r10_superdome.py`](verify/verify_r10_superdome.py),
[`verify/audit_r10_noncap_small_v.py`](verify/audit_r10_noncap_small_v.py),
[`verify/verify_r9_physical.py`](verify/verify_r9_physical.py),
[`verify/verify_r8_finite_z.py`](verify/verify_r8_finite_z.py),
[`verify/verify_onering_standalone.py`](verify/verify_onering_standalone.py), and
[`verify/verify_finite_z_standalone.py`](verify/verify_finite_z_standalone.py)).
All metrics in the tables below are auto-computed directly from the JSON files and
archived in [`catalog.json`](catalog.json).

![Verified Record Progression (Rounds 0–12)](figures/progression_pareto.png)
*(Vector version: [`figures/progression_pareto.svg`](figures/progression_pareto.svg))*

---

## Round 12 Highlights

- **Track 1 — First Sub-200v (`196v / 388f`, `min_deg = 4`) Macroscopic Regular Tetrahedron & All-Time Super-Dome World Record (`Z_max/D = 0.23600 = 1/4.237`, `Vol = 2.1742×`, `Θ_cap = 41.02°`, `0` Fans!) + Rim-Subtension Dichotomy Theorem:**
  - **All-Time Tallest & First Sub-200v Macroscopic Regular Tetrahedron (`−24v` AND `+15.3%` Taller vs. R11!):** [`polyhedron_196v_ns7_r12_sub200_zm2360_certified.json`](examples/champions/polyhedron_196v_ns7_r12_sub200_zm2360_certified.json) & [`cap_51v_ns7_r12_sub200_zm2360_certified.json`](examples/champions/cap_51v_ns7_r12_sub200_zm2360_certified.json) — replaces all six `8v` `NS8` wings on the forced 3-cycle with Universal `7v` `NS7` gadgets (`51v / 97f` cap $\to$ **$196\text{v} / 388\text{f}$** regular tet, $\min\deg = 4$), shattering the Super-Dome ceiling to **$Z_{\max}/D = 0.23600 = 1/4.237$**, **$2.1742\times$** flat regular-tetrahedron volume, **$\Theta_{\text{cap}} = 41.02^\circ$**, **74,884** exact 3D half-spaces $< 0$, 216-bit (`65-dps`) `mpmath.iv` Z3 UNSAT in **`1 iter` (`1,715e + 1,512x + 0f + 0 T4`, `wr = 0.9287`, `37.8s`)** + 60/60 80-dps exact 3D unfolding cross-checks (verified by [`verify/verify_r12_superdome.py`](verify/verify_r12_superdome.py), with intermediate milestones `zm2150`/`zm2280` archived in `examples/history/` and 1:1 100 mm STL/OBJ meshes & raw hairline SVG in [`models/`](#11-true-scale-3d-printable--paper-craft-models-models)).
  - **Rim-Subtension & Convex-Core Dichotomy Theorem:** Independently verified by [`verify/verify_pent5_dichotomy.py`](verify/verify_pent5_dichotomy.py): on a 3-rim equilateral base (rim subtension $120^\circ > 90^\circ$), **zero** convex $k$-gon cores ($k = 4, 5$) achieve $0$ macro escapes across 250 distorted + unequal-$K_i$ trials (`0/150` pentagons, `0/100` quads even at $k_{\text{margin}} = 0.0^\circ$), and 4-rim squares ($90^\circ$ boundary) also leave $\ge 2$ escapes — whereas a 5-rim pentagon ($72^\circ < 90^\circ$) immediately opens a **`17.61°` strictly-interior physical wing window** for `PENT5`!
- **Track 2 — 266-Bit Finite-Height Certification of BOTH All-Time Zero-Deg-3 World Records (`87v / 170f` Lens & `104v / 204f` Regular Tetrahedron, Both `min_deg = 4`!):**
  Upgrades Round 11's asymptotic `87v` and `104v` zero-deg-3 records to **literal finite-height 3D coordinates $Q_i \in \mathbb{Q}^3$** with 266-bit (`80-dps`) outward-rounded `mpmath.iv` Z3 CEGAR UNSAT, 160-dps cap unfolding cross-checks, **60/60 300-dps full closed-3D Wilson spanning tree cross-checks**, and watertight 1:1 100 mm STL/OBJ meshes (independently audited zero-trust by [`verify/audit_r12_finite_z_87_104.py`](verify/audit_r12_finite_z_87_104.py)):
  - **All-Time Smallest Closed 3D Polyhedron (266-Bit Finite-Z Certified, `min_deg = 4`, `245×` Taller than R8 `87v` deg-3!):** [`polyhedron_87v_170f_zerodeg3_r12_finite_z_certified.json`](examples/champions/polyhedron_87v_170f_zerodeg3_r12_finite_z_certified.json) — **$V = 87, E = 255, F = 170, \min\deg = 4$**, **$H_{\text{total}}/D = 2.505 \times 10^{-10}$**, **14,280** exact LCM-integer 3D half-spaces $< 0$, **ALL 5 Dual-Tree Z3 cases (`C_+ 1p, C_- 1p, AB, BC, CA`; strictly right-bank) UNSAT** (`wr = 0.7920`), **95/95** 160-dps cap + **60/60** 300-dps full closed-3D Wilson cross-checks!
  - **All-Time Smallest Closed Regular Tetrahedron (266-Bit Finite-Z Certified, `min_deg = 4`, `2×` Taller & `−8v` vs. R10 `112v`!):** [`polyhedron_104v_204f_regtet_zerodeg3_r12_finite_z_certified.json`](examples/champions/polyhedron_104v_204f_regtet_zerodeg3_r12_finite_z_certified.json) — **$V = 104, E = 306, F = 204, \min\deg = 4$**, **$Z_{\max}/D = 4.899 \times 10^{-10}$**, **20,604** exact LCM-integer 3D half-spaces $< 0$, 4× exact orientation-preserving congruent `28v` caps, 80-dps `mpmath.iv` Z3 UNSAT (`wr = 0.5900`, `25.1s`), **60/60** 160-dps cap + **60/60** 300-dps full closed-3D Wilson cross-checks! *(Round 8's `97v` zero-deg-3 lens remains in `champions/` as the **tallest sub-100 finite-Z lens** at $H/D = 1/17,751$!)*
- **Track 3 — Exhaustive `28v` Sharpness & Three Exact Sub-28v Obstruction Theorems:**
  Closes every sub-28v reduction across four surgical attacks (allowing both `min_int_deg = 4` and `min_int_deg = 3`, Mode B & full Mode C): **100% exhaustive** `2,530` 6v acute topologies (`0 / 2,530`, `min_surv = 3`), `800` 7v obtuse `91.5°` topologies (`0 / 800`, `min_surv = 5`), `6` coupled double-pocket topologies (`25v–27v`, `0` UNSAT), `2` coupled 7v hub-fan `H` orientations (`27v`, `0 / 9` UNSAT), and all `43` concave-lift-feasible 1-edge contractions of `cap_28v_3rim_zerodeg3.json` (`0 / 43` UNSAT) — proving **Theorem 1 (Altitude-Circle Dichotomy & Two-Way $l$-Bulldozing)**, **Theorem 2 (Reflex-Corner Outer Rim Pocket Escape)**, and **Theorem 3 (`7v` Coupled-$H$ Upper-Reflex Half-Plane Incompatibility)**, making the `28v = 3 + 2 + 2 + 3×7` vertex budget (and `87v` lens / `104v` regular tet) geometrically airtight!

---

## Earlier Milestones (Rounds 4–11)

- **Round 11:** First `Z_max/D > 1/5` Super-Dome (`1/4.884`, `220v`, archived in `examples/history/` after R12's `196v` `1/4.237` record!) + `HEX6` Even-Polygon 2-Hub Shielding Obstruction; Universal `NS7` + Homotopy Wide `NS8` eliminating the degree-3 penalty (`28v` cap [`cap_28v_3rim_zerodeg3.json`](examples/champions/cap_28v_3rim_zerodeg3.json), plus `87v`/`104v` upgraded to 266-bit finite-Z certification in R12!); four exact `150.000°` sealing theorems (Inside-Out A1–A2 & `128.28°` Swing-Door / Cantilever-Detachment B1–B2); and **still-unbeaten** `101.5×` Tactile-Dihedral (`δ_min = 2.802e-3°`, [`polyhedron_220v_436f_r11_ns8_tactile_zm09_certified.json`](examples/champions/polyhedron_220v_436f_r11_ns8_tactile_zm09_certified.json)), all-time lowest finite-Z curvature ratio (`κ = 10^6.185`, `0 ext / 0 fan`, [`polyhedron_220v_436f_r11_ns8_lowkappa_zm05_certified.json`](examples/champions/polyhedron_220v_436f_r11_ns8_lowkappa_zm05_certified.json)), first macroscopic `54v` zero-splitter `208v` tet ($Z/D = 1/12.5$, [`polyhedron_208v_412f_r11_54v_nosplitter_zm08_certified.json`](examples/champions/polyhedron_208v_412f_r11_54v_nosplitter_zm08_certified.json)), and `5.94×` tactile pure-edge `F8` ([`polyhedron_220v_436f_r11_f8_tactile_zm035_certified.json`](examples/champions/polyhedron_220v_436f_r11_f8_tactile_zm035_certified.json)).
- **Round 10:** First 266-bit finite-height certification of `94v` lens & `112v` regular tet (superseded in R12 by `87v` & `104v`, archived in `examples/history/`); `220v` Tactile Fat-1× zero-fan companion ([`polyhedron_220v_436f_ns8_r10_tactile_fat1x_certified.json`](examples/champions/polyhedron_220v_436f_ns8_r10_tactile_fat1x_certified.json), $Z/D = 1/8.33, \theta_{\min} = 1.046^\circ$); Super-Dome `1/5.13` & `55.3×` tactile dihedral stepping stones (archived in `examples/history/`); **3D Spherical-Gauss-Map Anti-Delaunay Obstruction**, **General Mode B Dichotomy & 4-Line Acute-Cap Theorem**, **Quadratic Coupling Law**, and **Random-Tree Illusion** on non-cap 3D hulls.
- **Round 9:** Zero-deg-3 vertex-count revolution via the **mirrored-`NS8` zero-`w_H2` hub** (`30v` cap [`r9_cap_30v_3rim_zerodeg3.json`](examples/history/r9_cap_30v_3rim_zerodeg3.json), superseded by R11 `28v`, plus `94v` lens and `112v` regular tet); hand-holdable physical-3D champions at $Z/D = 1/8.33, d/D = 1/293.4, \theta_{\min} = 1.065^\circ$ ([`polyhedron_220v_436f_ns8_r9_physical_zm12_certified.json`](examples/champions/polyhedron_220v_436f_ns8_r9_physical_zm12_certified.json)) & fat-angle edge-only `F8` at $\theta_{\min} = 2.166^\circ$ ([`polyhedron_220v_436f_f8_r9_physical_certified.json`](examples/champions/polyhedron_220v_436f_f8_r9_physical_certified.json)) & tall domed `1/5.27`; all-time closed 3D & open cap angle record **`151.8485°`** (`SNSF-Q86`, [`polyhedron_2116v_4228f_regtet_snsfq86_k16d6_151deg.json`](examples/champions/polyhedron_2116v_4228f_regtet_snsfq86_k16d6_151deg.json), 8,933,764 exact half-spaces $< 0$); and the Exact 3D Finite-Curvature Pocket-Wall & Planar Anti-Delaunay Stokes Theorems.
- **Round 8:** Macroscopic finite-height certification of `97v` zero-deg-3 lens at $H/D = 1/17,751$ ([`polyhedron_97v_190f_zerodeg3_r8_finite_z_certified.json`](examples/champions/polyhedron_97v_190f_zerodeg3_r8_finite_z_certified.json), within $1.33\times$ of its exact physical unfolding ceiling!) and `87v` deg-3 lens at $H/D = 1.024 \times 10^{-12}$ ([`r8_polyhedron_87v_170f_lens_r8_finite_z_certified.json`](examples/history/r8_polyhedron_87v_170f_lens_r8_finite_z_certified.json), superseded in R12 by our `245×` taller zero-deg-3 `87v`!) — plus sub-$165^\circ$ finite-height "One Ring" Flagship 2 ([`polyhedron_flagship2_93v_364v_sub165_certified.json`](examples/champions/polyhedron_flagship2_93v_364v_sub165_certified.json), $164.5905^\circ$, $Z_{\max}/D = 1/51.70$) & 1× printable `220v` Flagship 1B ($169.38^\circ$, $Z/D = 1/29.86$) / 1A ($167.84^\circ$); multi-rim open cap `MWF63` ([`cap_480v_99rim_6xmwf63_k15d6_151deg.json`](examples/champions/cap_480v_99rim_6xmwf63_k15d6_151deg.json), $151.9502^\circ$); and the $150.000^\circ$ Thales Disk + Polygon Angle-Sum Theorem.
- **Round 7:** First macroscopic finite-height 3D counterexamples ($Z_{\max}/D = 1/18.78$ and drawable $1/25.97$, superseded in R9/R10); ultra-spread 1× strictly convex champions reaching **$d_{\min}/D = 1/60.49$** (6-rim S8: [`cap_57v_6rim_s8_ultra_spread.json`](examples/champions/cap_57v_6rim_s8_ultra_spread.json)), **$1/101.12$** (3-rim equilateral flat-rim: [`cap_57v_3rim_s8_equil_spread.json`](examples/champions/cap_57v_3rim_s8_equil_spread.json)), **$\theta_{\min} = 2.5318^\circ$** ([`cap_57v_3rim_f8_max_thetamin.json`](examples/champions/cap_57v_3rim_f8_max_thetamin.json)), and first flat-rim 6-rim cap; diagonal-flipped `MWF31` (`154.06°`) & first sub-$160^\circ$ closed 3D polyhedron (`484v`, $158.34^\circ$).
- **Round 6:** Zero-splitter strictly convex pure-`edgeScore` caps ([`cap_54v_3rim_nosplitter_ns8_spread.json`](examples/champions/cap_54v_3rim_nosplitter_ns8_spread.json) at $54\text{v}, \min d_{\text{int}} = 4, d_{\min}/D = 1/396.0$ and [`cap_51v_6rim_nosplitter_barish7.json`](examples/champions/cap_51v_6rim_nosplitter_barish7.json) at $51\text{v}$); non-Barish abstract benchmarks (`42v` blind zero-deg-3, `22v` $1/49.8$ spread, `55v` Clamshell Open-Spiral); and four structural obstruction theorems.
- **Round 5:** Sub-100-vertex closed 3D lens polyhedra (`87v` & `97v`); two-point "One Ring" zero-deg-3 Pareto frontier; and plain 3-rim `158.33°` cap ([`cap_123v_3rim_158deg_zerodeg3.json`](examples/champions/cap_123v_3rim_158deg_zerodeg3.json)).
- **Round 4:** Smallest strictly convex 3-rim cap ([`cap_28v_3rim_stacked.json`](examples/champions/cap_28v_3rim_stacked.json), **28v / 51f**, purely stacked) and 3-digit pure-integer 2D grid champions ($\le 500$ for 3-rim, $\le 950$ for 6-rim).

---

## Master Record Holders

### Closed Strictly Convex 3D Polyhedra

| Record Category | File | $V$ | $E$ | $F$ | $\min\deg$ | Exact 3D Half-Spaces | $\theta_{\max}^{3\text{D}}$ | Height / Tactile / Spread | Max $P / Z$ bits |
| :--- | :--- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| **Smallest Closed 3D Polyhedron (266b Finite-Z, Zero-Deg-3!)** (R12, 28v+62v lens, 1:1 STL) | [`polyhedron_87v_170f_zerodeg3_r12_finite_z_certified.json`](examples/champions/polyhedron_87v_170f_zerodeg3_r12_finite_z_certified.json) | **87** | 255 | **170** | **4** | 14,280 | $179.9936^\circ$ | **$H/D = 2.505\times 10^{-10}$** (266b `iv`, 5/5 Z3 + 60/60 300-dps) | 101 / 433 |
| **Tallest Sub-100 Finite-Z Zero-Deg-3 Lens** (R8, 31v+69v lens, 1:1 STL) | [`polyhedron_97v_190f_zerodeg3_r8_finite_z_certified.json`](examples/champions/polyhedron_97v_190f_zerodeg3_r8_finite_z_certified.json) | **97** | 285 | **190** | **4** | 17,860 | $178.1699^\circ$ | **$H/D = 1/17,751$** (216b `iv`, 5/5 Z3) | 53 / 160 |
| **Smallest Closed Regular Tet (266b Finite-Z, Zero-Deg-3!)** (R12, $4\times 28\text{v}$, 1:1 STL) | [`polyhedron_104v_204f_regtet_zerodeg3_r12_finite_z_certified.json`](examples/champions/polyhedron_104v_204f_regtet_zerodeg3_r12_finite_z_certified.json) | **104** | 306 | **204** | **4** | 20,604 | $179.8862^\circ$ | **$Z_{\max}/D = 4.899\times 10^{-10}$** (266b `iv`, 60/60 300-dps) | 486 / 464 |
| **Tallest & First Sub-200v Macroscopic 3D (`1/4.237`!)** (R12 `51v NS7` Super-Dome, **0 Fans**, 1:1 STL) | [`polyhedron_196v_ns7_r12_sub200_zm2360_certified.json`](examples/champions/polyhedron_196v_ns7_r12_sub200_zm2360_certified.json) | **196** | 582 | **388** | **4** | **74,884** | $179.9701^\circ$ | **$Z_{\max}/D = 0.23600 = 1/4.237$** (**$2.174\times$ vol**, $\Theta=41.02^\circ$) | 215 / 210 |
| **First Macroscopic Zero-Splitter Tet** (R11, $4\times 54\text{v}$, 0 Fans, 1:1 STL) | [`polyhedron_208v_412f_r11_54v_nosplitter_zm08_certified.json`](examples/champions/polyhedron_208v_412f_r11_54v_nosplitter_zm08_certified.json) | **208** | 618 | **412** | **4** | **84,460** | $179.5194^\circ$ | **$Z_{\max}/D = 1/12.50$** ($1.485\times$ vol, $d/D=1/415$) | 39 / 41 |
| **Tactile-Dihedral Champion (`101.5×` R9!)** (R11, 0 Fans, 1:1 STL) | [`polyhedron_220v_436f_r11_ns8_tactile_zm09_certified.json`](examples/champions/polyhedron_220v_436f_r11_ns8_tactile_zm09_certified.json) | 220 | 654 | 436 | **4** | 94,612 | $175.3233^\circ$ | **$\delta_{\min}=2.802\text{e-}3^\circ$**, **$\kappa=10^{6.36}$**, $Z/D=1/11.1$ | 39 / 41 |
| **Lowest Finite-Z Curvature Ratio (`0 ext/0 fan`)** (R11, 1:1 STL) | [`polyhedron_220v_436f_r11_ns8_lowkappa_zm05_certified.json`](examples/champions/polyhedron_220v_436f_r11_ns8_lowkappa_zm05_certified.json) | 220 | 654 | 436 | **4** | 94,612 | $176.0491^\circ$ | **$\kappa=10^{6.185}$**, **$\delta_{\min}=1.82\text{e-}3^\circ$**, $Z/D=1/20.0$ | 39 / 41 |
| **Tactile Pure-Edge `F8` Champion (`5.94×` $\delta_{\min}$)** (R11, 1:1 STL) | [`polyhedron_220v_436f_r11_f8_tactile_zm035_certified.json`](examples/champions/polyhedron_220v_436f_r11_f8_tactile_zm035_certified.json) | 220 | 654 | 436 | 3 | 94,612 | $176.0454^\circ$ | **$\delta_{\min}=3.76\text{e-}4^\circ$**, **$\kappa=10^{7.56}$**, $\theta_{\min}=1.45^\circ$ | 39 / 41 |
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
| **R12 Sub-200v Super-Dome 196v RegTet (1:1, `0.236`!, 2.174× Vol, 0 Fans)** | [`STL`](models/polyhedron_196v_ns7_r12_sub200_zm2360_1to1_100mm.stl) | [`OBJ`](models/polyhedron_196v_ns7_r12_sub200_zm2360_1to1_100mm.obj) | — | [`polyhedron_196v_ns7_r12_sub200_zm2360_certified.json`](examples/champions/polyhedron_196v_ns7_r12_sub200_zm2360_certified.json) | **$V=196, F=388, \min\deg=4$**, **$Z_{\max}/D = 1/4.237$**, $\Theta_{\text{cap}} = 41.02^\circ$ |
| **R12 Sub-200v Super-Dome 51v NS7 Cap (1:1)** | [`STL`](models/cap_51v_ns7_r12_sub200_zm2360_1to1_100mm.stl) | [`OBJ`](models/cap_51v_ns7_r12_sub200_zm2360_1to1_100mm.obj) | [`SVG`](models/cap_51v_ns7_r12_sub200_zm2360_100mm_raw_hairline.svg) | [`cap_51v_ns7_r12_sub200_zm2360_certified.json`](examples/champions/cap_51v_ns7_r12_sub200_zm2360_certified.json) | **$V=51, F=97, \min d_{\text{int}}=4$**, **$Z_{\max}/D = 1/4.237$**, 0 fans |
| **R12 Certified 104v Zero-Deg-3 RegTet (1:1, 266b `iv`)** | [`STL`](models/polyhedron_104v_204f_regtet_zerodeg3_r12_finite_z_certified_1to1_100mm.stl) | [`OBJ`](models/polyhedron_104v_204f_regtet_zerodeg3_r12_finite_z_certified_1to1_100mm.obj) | — | [`polyhedron_104v_204f_regtet_zerodeg3_r12_finite_z_certified.json`](examples/champions/polyhedron_104v_204f_regtet_zerodeg3_r12_finite_z_certified.json) | **$V=104, F=204, \min\deg=4$**, **$Z_{\max}/D = 4.90\times 10^{-10}$** (266b `iv`) |
| **R12 Certified 87v Zero-Deg-3 Lens (1:1, 266b `iv`, 5/5 Z3)** | [`STL`](models/polyhedron_87v_170f_zerodeg3_r12_finite_z_certified_1to1_100mm.stl) | [`OBJ`](models/polyhedron_87v_170f_zerodeg3_r12_finite_z_certified_1to1_100mm.obj) | — | [`polyhedron_87v_170f_zerodeg3_r12_finite_z_certified.json`](examples/champions/polyhedron_87v_170f_zerodeg3_r12_finite_z_certified.json) | **$V=87, F=170, \min\deg=4$**, **$H_{\text{total}}/D = 2.50\times 10^{-10}$** (266b `iv`) |
| **R11 Tactile-Dihedral 220v RegTet (1:1, 101.5× $\delta_{\min}$, 0 Fans)** | [`STL`](models/polyhedron_220v_r11_ns8_tactile_zm09_1to1_100mm.stl) | [`OBJ`](models/polyhedron_220v_r11_ns8_tactile_zm09_1to1_100mm.obj) | — | [`polyhedron_220v_436f_r11_ns8_tactile_zm09_certified.json`](examples/champions/polyhedron_220v_436f_r11_ns8_tactile_zm09_certified.json) | $V=220, F=436, \min\deg=4$, **$\delta_{\min}=2.802\text{e-}3^\circ$**, **$\kappa=10^{6.36}$** |
| **R11 Tactile-Dihedral 57v Open Cap (1:1)** | [`STL`](models/cap_57v_r11_ns8_tactile_zm09_1to1_100mm.stl) | [`OBJ`](models/cap_57v_r11_ns8_tactile_zm09_1to1_100mm.obj) | [`SVG`](models/cap_57v_r11_ns8_tactile_zm09_raw_hairline.svg) | [`cap_57v_r11_ns8_tactile_zm09_certified.json`](examples/champions/cap_57v_r11_ns8_tactile_zm09_certified.json) | $V=57, F=109, \min d_{\text{int}}=4$, $Z/D=1/11.1$, $d/D=1/398.3$ |
| **R11 Lowest-$\kappa$ Pure-Edge 220v RegTet (1:1, `0 ext/0 fan`)** | [`STL`](models/polyhedron_220v_r11_ns8_lowkappa_zm05_1to1_100mm.stl) | [`OBJ`](models/polyhedron_220v_r11_ns8_lowkappa_zm05_1to1_100mm.obj) | — | [`polyhedron_220v_436f_r11_ns8_lowkappa_zm05_certified.json`](examples/champions/polyhedron_220v_436f_r11_ns8_lowkappa_zm05_certified.json) | $V=220, F=436, \min\deg=4$, **$\kappa=10^{6.185}$**, **$\delta_{\min}=1.82\text{e-}3^\circ$** |
| **R11 Lowest-$\kappa$ Pure-Edge 57v Open Cap (1:1)** | [`STL`](models/cap_57v_r11_ns8_lowkappa_zm05_1to1_100mm.stl) | [`OBJ`](models/cap_57v_r11_ns8_lowkappa_zm05_1to1_100mm.obj) | [`SVG`](models/cap_57v_r11_ns8_lowkappa_zm05_raw_hairline.svg) | [`cap_57v_r11_ns8_lowkappa_zm05_certified.json`](examples/champions/cap_57v_r11_ns8_lowkappa_zm05_certified.json) | $V=57, F=109, \min d_{\text{int}}=4$, $Z/D=1/20.0$, **0 ext / 0 fan** |
| **R11 Zero-Splitter `54v` 208v RegTet (1:1, 0 Fans)** | [`STL`](models/polyhedron_208v_r11_54v_nosplitter_zm08_1to1_100mm.stl) | [`OBJ`](models/polyhedron_208v_r11_54v_nosplitter_zm08_1to1_100mm.obj) | — | [`polyhedron_208v_412f_r11_54v_nosplitter_zm08_certified.json`](examples/champions/polyhedron_208v_412f_r11_54v_nosplitter_zm08_certified.json) | **$V=208, F=412, \min\deg=4$**, **$Z/D=1/12.50$**, $1.485\times$ vol |
| **R11 Zero-Splitter `54v` Open Cap (1:1)** | [`STL`](models/cap_54v_r11_54v_nosplitter_zm08_1to1_100mm.stl) | [`OBJ`](models/cap_54v_r11_54v_nosplitter_zm08_1to1_100mm.obj) | [`SVG`](models/cap_54v_r11_54v_nosplitter_zm08_raw_hairline.svg) | [`cap_54v_r11_54v_nosplitter_zm08_certified.json`](examples/champions/cap_54v_r11_54v_nosplitter_zm08_certified.json) | **$V=54, F=103, \min d_{\text{int}}=4$**, **$Z/D=1/12.50$**, 0 fans |
| **R11 Tactile Pure-Edge `F8` 220v RegTet (1:1, 5.94× $\delta_{\min}$)** | [`STL`](models/polyhedron_220v_r11_f8_tactile_zm035_1to1_100mm.stl) | [`OBJ`](models/polyhedron_220v_r11_f8_tactile_zm035_1to1_100mm.obj) | — | [`polyhedron_220v_436f_r11_f8_tactile_zm035_certified.json`](examples/champions/polyhedron_220v_436f_r11_f8_tactile_zm035_certified.json) | $V=220, F=436$, **$\delta_{\min}=3.76\text{e-}4^\circ$**, **$\kappa=10^{7.56}$**, **0 ext / 0 fan** |
| **R11 Tactile Pure-Edge `F8` 57v Open Cap (1:1)** | [`STL`](models/cap_57v_r11_f8_tactile_zm035_1to1_100mm.stl) | [`OBJ`](models/cap_57v_r11_f8_tactile_zm035_1to1_100mm.obj) | [`SVG`](models/cap_57v_r11_f8_tactile_zm035_raw_hairline.svg) | [`cap_57v_r11_f8_tactile_zm035_certified.json`](examples/champions/cap_57v_r11_f8_tactile_zm035_certified.json) | $V=57, F=109$, $Z/D=1/28.6$, $\theta_{\min}=1.45^\circ$ (0 ext / 0 fan) |
| **R10 Tactile Fat-1× 220v RegTet (1:1, 0 Fans)** | [`STL`](models/polyhedron_220v_ns8_r10_tactile_fat1x_1to1_100mm.stl) | [`OBJ`](models/polyhedron_220v_ns8_r10_tactile_fat1x_1to1_100mm.obj) | — | [`polyhedron_220v_436f_ns8_r10_tactile_fat1x_certified.json`](examples/champions/polyhedron_220v_436f_ns8_r10_tactile_fat1x_certified.json) | $V=220, F=436, \min\deg=4$, $\theta_{\min}=1.05^\circ$, $d/D=1/313$, $\delta_{\min}=5.36\text{e-}4^\circ$ |
| **R10 Tactile Fat-1× 57v Open Cap (1:1)** | [`STL`](models/cap_57v_ns8_r10_tactile_fat1x_1to1_100mm.stl) | [`OBJ`](models/cap_57v_ns8_r10_tactile_fat1x_1to1_100mm.obj) | [`SVG`](models/cap_57v_ns8_r10_tactile_fat1x_raw_hairline.svg) | [`cap_57v_ns8_r10_tactile_fat1x_certified.json`](examples/champions/cap_57v_ns8_r10_tactile_fat1x_certified.json) | $V=57, F=109, \min d_{\text{int}}=4$, $\theta_{\min}=1.05^\circ$ (0 fans) |
| **R9 Hand-Holdable Physical 220v RegTet (1:1)** | [`STL`](models/polyhedron_220v_ns8_r9_physical_zm12_1to1_100mm.stl) | [`OBJ`](models/polyhedron_220v_ns8_r9_physical_zm12_1to1_100mm.obj) | — | [`polyhedron_220v_436f_ns8_r9_physical_zm12_certified.json`](examples/champions/polyhedron_220v_436f_ns8_r9_physical_zm12_certified.json) | $V=220, F=436, \min\deg=4$, **$Z/D = 1/8.33$**, **$d/D = 1/293.4$**, **$\theta_{\min}=1.06^\circ$** |
| **R9 Hand-Holdable Physical 57v Cap (1:1)** | [`STL`](models/cap_57v_ns8_r9_physical_zm12_1to1_100mm.stl) | [`OBJ`](models/cap_57v_ns8_r9_physical_zm12_1to1_100mm.obj) | [`SVG`](models/cap_57v_ns8_r9_physical_zm12_raw_hairline.svg) | [`cap_57v_ns8_r9_physical_zm12_certified.json`](examples/champions/cap_57v_ns8_r9_physical_zm12_certified.json) | $V=57, F=109, \min d_{\text{int}}=4$, **$Z/D = 1/8.33$**, **$d/D = 1/293.4$** |
| **R9 Fat-Angle Edge-Only F8 220v RegTet (1:1)** | [`STL`](models/polyhedron_220v_f8_r9_physical_1to1_100mm.stl) | [`OBJ`](models/polyhedron_220v_f8_r9_physical_1to1_100mm.obj) | — | [`polyhedron_220v_436f_f8_r9_physical_certified.json`](examples/champions/polyhedron_220v_436f_f8_r9_physical_certified.json) | $V=220, F=436$, **$Z/D = 1/13.52$**, **$d/D = 1/425.1$**, **$\theta_{\min}=2.17^\circ$** (0 fans) |
| **R9 Fat-Angle Edge-Only F8 57v Cap (1:1)** | [`STL`](models/cap_57v_f8_r9_physical_1to1_100mm.stl) | [`OBJ`](models/cap_57v_f8_r9_physical_1to1_100mm.obj) | [`SVG`](models/cap_57v_f8_r9_physical_raw_hairline.svg) | [`cap_57v_f8_r9_physical_certified.json`](examples/champions/cap_57v_f8_r9_physical_certified.json) | $V=57, F=109$, **$Z/D = 1/13.52$**, **$\theta_{\min}=2.17^\circ$** |
| **R8 One Ring Sub-165° 364v Polyhedron (1:1)** | [`STL`](models/polyhedron_flagship2_93v_364v_sub165_truescale_1to1.stl) | [`OBJ`](models/polyhedron_flagship2_93v_364v_sub165_truescale_1to1.obj) | — | [`polyhedron_flagship2_93v_364v_sub165_certified.json`](examples/champions/polyhedron_flagship2_93v_364v_sub165_certified.json) | $V=364, F=724, \min\deg=4$, **$\theta_{\max}=164.59^\circ$**, $Z_{\max}/D = 1/51.7$ |
| **R8 One Ring Sub-165° 93v Open Cap (1:1)** | [`STL`](models/cap_flagship2_93v_364v_sub165_truescale_1to1.stl) | [`OBJ`](models/cap_flagship2_93v_364v_sub165_truescale_1to1.obj) | — | [`cap_flagship2_93v_364v_sub165_certified.json`](examples/champions/cap_flagship2_93v_364v_sub165_certified.json) | $V=93, F=181, \min d_{\text{int}}=4$, **$\theta_{\max}=164.59^\circ$**, $Z_{\max}/D = 1/51.7$ |
| **R8 One Ring 1× Sub-170° 220v Polyhedron (1:1)** | [`STL`](models/polyhedron_flagship1b_57v_220v_truescale169_truescale_1to1.stl) | [`OBJ`](models/polyhedron_flagship1b_57v_220v_truescale169_truescale_1to1.obj) | — | [`polyhedron_flagship1b_57v_220v_truescale169_certified.json`](examples/champions/polyhedron_flagship1b_57v_220v_truescale169_certified.json) | $V=220, F=436, \min\deg=4$, **$\theta_{\max}=169.38^\circ$**, $Z/D=1/29.9$, $d/D=1/660$ |
| **R8 One Ring Sub-168° 220v Polyhedron (1:1)** | [`STL`](models/polyhedron_flagship1a_57v_220v_sub168_truescale_1to1.stl) | [`OBJ`](models/polyhedron_flagship1a_57v_220v_sub168_truescale_1to1.obj) | — | [`polyhedron_flagship1a_57v_220v_sub168_certified.json`](examples/champions/polyhedron_flagship1a_57v_220v_sub168_certified.json) | $V=220, F=436, \min\deg=4$, **$\theta_{\max}=167.84^\circ$**, $Z_{\max}/D = 1/48.9$ |
| **R8 Certified 97v Zero-Deg-3 Lens (1:1, Tallest Sub-100!)** | [`STL`](models/polyhedron_97v_190f_zerodeg3_r8_1to1_100mm.stl) | [`OBJ`](models/polyhedron_97v_190f_zerodeg3_r8_1to1_100mm.obj) | — | [`polyhedron_97v_190f_zerodeg3_r8_finite_z_certified.json`](examples/champions/polyhedron_97v_190f_zerodeg3_r8_finite_z_certified.json) | $V=97, F=190, \min\deg=4$, **$H_{\text{total}}/D = 1/17,751$** |
| *R11 Historical Super-Dome 220v & 57v (1/4.884)* | [`tet`](models/polyhedron_220v_ns8_r11_superdome_zm2048_1to1_100mm.stl) · [`cap`](models/cap_57v_ns8_r11_superdome_zm2048_1to1_100mm.stl) | [`tet`](models/polyhedron_220v_ns8_r11_superdome_zm2048_1to1_100mm.obj) · [`cap`](models/cap_57v_ns8_r11_superdome_zm2048_1to1_100mm.obj) | [`SVG`](models/cap_57v_ns8_r11_superdome_zm2048_raw_hairline.svg) | [`r11_dome`](examples/history/r11_polyhedron_220v_436f_ns8_r11_superdome_zm2048_certified.json) · [`r11_cap`](examples/history/r11_cap_57v_ns8_r11_superdome_zm2048_certified.json) | *R11 baseline: $Z/D=1/4.884$ ($2.018\times$ vol)* |
| *R10 Historical Certified 112v RegTet & 94v Lens* | [`112v`](models/polyhedron_112v_220f_regtet_zerodeg3_r10_finite_z_certified_1to1_100mm.stl) · [`94v`](models/polyhedron_94v_184f_zerodeg3_r10_finite_z_certified_1to1_100mm.stl) | [`112v`](models/polyhedron_112v_220f_regtet_zerodeg3_r10_finite_z_certified_1to1_100mm.obj) · [`94v`](models/polyhedron_94v_184f_zerodeg3_r10_finite_z_certified_1to1_100mm.obj) | — | [`r10_112v`](examples/history/r10_polyhedron_112v_220f_regtet_zerodeg3_r10_finite_z_certified.json) · [`r10_94v`](examples/history/r10_polyhedron_94v_184f_zerodeg3_r10_finite_z_certified.json) | *R10 baselines: $2.45\times 10^{-10}$ & $5.00\times 10^{-10}$* |
| *R8 Historical Certified 87v Deg-3 Lens* | [`STL`](models/polyhedron_87v_170f_lens_r8_1to1_100mm.stl) | [`OBJ`](models/polyhedron_87v_170f_lens_r8_1to1_100mm.obj) | — | [`r8_87v`](examples/history/r8_polyhedron_87v_170f_lens_r8_finite_z_certified.json) | *R8 baseline: $\min\deg=3$, $H/D = 1.024\times 10^{-12}$* |
| *R10 Historical Super-Dome (1/5.13) & Tactile (55.3×)* | [`dome`](models/polyhedron_220v_ns8_r10_tall_superdome_1to1_100mm.stl) · [`tact`](models/polyhedron_220v_ns8_r10_tactile_dihedral_1to1_100mm.stl) | [`dome`](models/polyhedron_220v_ns8_r10_tall_superdome_1to1_100mm.obj) · [`tact`](models/polyhedron_220v_ns8_r10_tactile_dihedral_1to1_100mm.obj) | [`dome`](models/cap_57v_ns8_r10_tall_superdome_raw_hairline.svg) · [`tact`](models/cap_57v_ns8_r10_tactile_dihedral_raw_hairline.svg) | [`r10_tall`](examples/history/r10_polyhedron_220v_436f_ns8_r10_tall_superdome_certified.json) · [`r10_tact`](examples/history/r10_polyhedron_220v_436f_ns8_r10_tactile_dihedral_certified.json) | *R10 baselines: $Z/D=1/5.13$ & $\delta_{\min}=1.53\text{e-}3^\circ$* |
| *R9 Historical Tall Domed 220v & 57v (1/5.27)* | [`tet`](models/polyhedron_220v_ns8_r9_tall_domed_1to1_100mm.stl) · [`cap`](models/cap_57v_ns8_r9_tall_domed_1to1_100mm.stl) | [`tet`](models/polyhedron_220v_ns8_r9_tall_domed_1to1_100mm.obj) · [`cap`](models/cap_57v_ns8_r9_tall_domed_1to1_100mm.obj) | [`SVG`](models/cap_57v_ns8_r9_tall_domed_raw_hairline.svg) | [`r9_polyhedron_220v_...json`](examples/history/r9_polyhedron_220v_436f_ns8_tall_domed_certified.json) | *R9 baseline: $Z_{\max}/D = 1/5.27$ ($2.003\times$ vol)* |
| *R8 Historical 220v RegTet & 57v Cap (1/9.10)* | [`tet`](models/polyhedron_220v_436f_regular_tet_r8_1to1_100mm.stl) · [`cap`](models/cap_57v_ns8_r8_1to1_100mm.stl) | [`tet`](models/polyhedron_220v_436f_regular_tet_r8_1to1_100mm.obj) · [`cap`](models/cap_57v_ns8_r8_1to1_100mm.obj) | — | [`r8_polyhedron_220v_...json`](examples/history/r8_polyhedron_220v_436f_regular_tet_finite_z_certified.json) | *R8 baseline: $Z_{\max}/D = 1/9.10$, $d_{\min}/D = 1/546.7$* |
| *R7 Historical 220v Drawable / RegTet & Cap* | [`draw`](models/polyhedron_220v_drawable_tet_truescale_1to1.stl) · [`tet`](models/polyhedron_220v_regular_tet_truescale_1to1.stl) · [`cap`](models/cap_57v_finite_z_truescale_1to1.stl) | [`draw`](models/polyhedron_220v_drawable_tet_truescale_1to1.obj) · [`tet`](models/polyhedron_220v_regular_tet_truescale_1to1.obj) · [`cap`](models/cap_57v_finite_z_truescale_1to1.obj) | — | [`r7_polyhedron_220v_drawable...json`](examples/history/r7_polyhedron_220v_436f_drawable_tet_finite_z_certified.json) | *R7 baselines: $Z_{\max}/D = 1/25.97$ ($d/D=1/473$) & $1/18.78$* |

### Strictly Convex Open Caps

| Record Category | File | $V$ ($n_{\text{rim}}$) | $F$ | $\min d_{\text{int}}$ | Stacked? | $\theta_{\min}$ | $\theta_{\max}$ | $d_{\min}/D$ ($\log_{10}$) | $P / Z$ bits |
| :--- | :--- | ---: | ---: | ---: | :---: | ---: | ---: | ---: | ---: |
| **Smallest Zero-Deg-3 3-Rim Cap** (R11, Universal NS7, **ties 28v!**) | [`cap_28v_3rim_zerodeg3.json`](examples/champions/cap_28v_3rim_zerodeg3.json) | **28** (3) | **51** | **4** | No | $0.0000^\circ$ | $179.8129^\circ$ | $2.76\times 10^{-41}$ ($-40.56$) | 140 / 586 |
| **Smallest Purely Stacked 3-Rim Cap** | [`cap_28v_3rim_stacked.json`](examples/champions/cap_28v_3rim_stacked.json) | **28** (3) | **51** | 3 | **Yes** | $0.0000^\circ$ | $179.9942^\circ$ | $2.24\times 10^{-33}$ ($-32.65$) | 145 / 381 |
| **Tallest & Smallest Macroscopic Finite-Z Cap (`0.236`!)** (R12 `51v NS7`, 0 Fans) | [`cap_51v_ns7_r12_sub200_zm2360_certified.json`](examples/champions/cap_51v_ns7_r12_sub200_zm2360_certified.json) | **51** (3) | **97** | **4** | No | $0.0039^\circ$ | $179.9701^\circ$ | $1/4935.4$ ($-3.69$) | 35 / 208 |
| **Smallest Zero-Splitter 6-Rim Cap** (Barish7, pure `edgeScore`) | [`cap_51v_6rim_nosplitter_barish7.json`](examples/champions/cap_51v_6rim_nosplitter_barish7.json) | **51** (6) | **94** | 3 | No | $0.0549^\circ$ | $179.4237^\circ$ | $1/483.1$ ($-2.68$) | 11 / 30 |
| **Smallest Zero-Splitter Zero-Deg-3 Cap** (3-Rim NS8, shallow) | [`cap_54v_3rim_nosplitter_ns8_spread.json`](examples/champions/cap_54v_3rim_nosplitter_ns8_spread.json) | **54** (3) | **103** | **4** | No | $0.2640^\circ$ | $179.4493^\circ$ | $1/396.0$ ($-2.60$) | **10 / 24** |
| **First Macroscopic Finite-Z Zero-Splitter Cap** (R11, $Z/D=1/12.5$) | [`cap_54v_r11_54v_nosplitter_zm08_certified.json`](examples/champions/cap_54v_r11_54v_nosplitter_zm08_certified.json) | **54** (3) | **103** | **4** | No | $0.1325^\circ$ | $179.5194^\circ$ | **$1/415.5$ ($-2.62$)** | 35 / 39 |
| **Tactile-Dihedral Finite-Height Cap (`101.5×` $\delta_{\min}$)** (R11, 0 Fans) | [`cap_57v_r11_ns8_tactile_zm09_certified.json`](examples/champions/cap_57v_r11_ns8_tactile_zm09_certified.json) | 57 (3) | 109 | **4** | No | $0.7710^\circ$ | $175.3233^\circ$ | **$1/403.3$ ($-2.61$)** | 35 / 39 |
| **Lowest-$\kappa$ Pure-Edge Finite-Height Cap** (R11, $\kappa=10^{6.185}$) | [`cap_57v_r11_ns8_lowkappa_zm05_certified.json`](examples/champions/cap_57v_r11_ns8_lowkappa_zm05_certified.json) | 57 (3) | 109 | **4** | No | $0.7644^\circ$ | $176.0491^\circ$ | **$1/415.4$ ($-2.62$)** | 35 / 39 |
| **Tactile Pure-Edge `F8` Finite-Height Cap** (R11, $5.94\times$ $\delta_{\min}$) | [`cap_57v_r11_f8_tactile_zm035_certified.json`](examples/champions/cap_57v_r11_f8_tactile_zm035_certified.json) | 57 (3) | 109 | 3 | No | **$1.4544^\circ$** | $176.0454^\circ$ | $1/795.1$ ($-2.90$) | 35 / 39 |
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

> **Note:** The caps below use **abstract positive curvature weights $\kappa_z > 0$** rather than curvatures induced by a concave height lift $Z$ (they are *not* strictly convex 3D polyhedral caps, though the 55v Clamshell Open-Spiral triangulation is independently verified to be flat-rim strictly concave-liftable). Round 9's **Planar Anti-Delaunay Stokes Theorem**, Round 10's **3D Spherical-Gauss-Map & General Mode B Dichotomy Theorems**, and Round 11's **Inside-Out Sealing Theorems A1–A2 & Swing-Door Cantilever-Detachment Obstructions B1–B2** seal every known local, anti-Delaunay, inside-out, Mode B, and short-range 3D swing-door route below `150.000°`.

| Benchmark Category | File | $V$ ($n_{\text{rim}}$) | $F$ | $\min d_{\text{int}}$ | Z3 Mode | $\theta_{\min}$ | $\theta_{\max}$ | $d_{\min}/D$ ($\log_{10}$) | $P$ bits |
| :--- | :--- | ---: | ---: | ---: | :---: | ---: | ---: | ---: | ---: |
| **Widest True-Scale `22v` Zero-Deg-3 Cap** (7.5× wider than R2) | [`abstract_cap_22v_4rim_spread_deg4.json`](examples/champions/abstract_cap_22v_4rim_spread_deg4.json) | **22** (4) | **38** | **4** | Mode B | $0.0317^\circ$ | $179.6091^\circ$ | **$1/49.8$ ($-1.70$)** | 14 |
| **100% Blind-Discovered Zero-Deg-3 3-Rim Cap** (Zero Barish Pockets) | [`abstract_cap_42v_3rim_blind_deg4.json`](examples/champions/abstract_cap_42v_3rim_blind_deg4.json) | **42** (3) | **79** | **4** | Mode B | $0.7777^\circ$ | $174.9207^\circ$ | **$1/153.3$ ($-2.19$)** | 14 |
| **Pocket-Free Clamshell Open-Spiral** (Flat-Rim Concave-Liftable Triangulation, Abstract Peak Weights) | [`abstract_cap_55v_4rim_clamshell_spiral.json`](examples/champions/abstract_cap_55v_4rim_clamshell_spiral.json) | 55 (4) | 104 | 3 | Mode B | **$1.0081^\circ$** | **$169.8937^\circ$** | $1/549.8$ ($-2.74$) | 14 |
| **Lowest Max Angle Overall (Abstract)** | [`abstract_cap_63v_9rim_140deg.json`](examples/champions/abstract_cap_63v_9rim_140deg.json) | 63 (9) | 115 | **4** | Mode A | $0.0017^\circ$ | **$140.2505^\circ$** | $1.10\times 10^{-9}$ ($-8.96$) | 20 |

---

## Flagship Visualizations

### 1. Round 12 Sub-200v Super-Dome (`196v / 388f`, `Z_max/D = 1/4.237`, `2.174×` Vol, `0` Fans!) & Rim-Subtension Dichotomy

![Round 12 vs Round 11 Super-Dome Comparison](figures/r12_vs_r11_superdome_comparison.png)
*(Vector version: [`figures/r12_vs_r11_superdome_comparison.svg`](figures/r12_vs_r11_superdome_comparison.svg))*

| R12 Sub-200v Super-Dome `196v` RegTet ($Z/D = 1/4.237$, $\Theta = 41.02^\circ$) | R12 `51v NS7` Super-Dome Cap (1:1 True Scale, 0 Fans) |
| :---: | :---: |
| ![R12 Sub-200v 196v Polyhedron 3D](figures/r12_sub200_zm2360_polyhedron_196v_3d.png) | ![R12 51v NS7 Cap True Scale](figures/r12_sub200_zm2360_cap_51v_truescale.png) |
| [`SVG`](figures/r12_sub200_zm2360_polyhedron_196v_3d.svg) · [`JSON`](examples/champions/polyhedron_196v_ns7_r12_sub200_zm2360_certified.json) · [`STL`](models/polyhedron_196v_ns7_r12_sub200_zm2360_1to1_100mm.stl) | [`SVG`](figures/r12_sub200_zm2360_cap_51v_truescale.svg) · [`JSON`](examples/champions/cap_51v_ns7_r12_sub200_zm2360_certified.json) · [`Hairline`](models/cap_51v_ns7_r12_sub200_zm2360_100mm_raw_hairline.svg) |

![Round 12 PENT5 Rim-Subtension Dichotomy Theorem](figures/r12_pent5_rim_subtension_dichotomy.png)
*(Vector version: [`figures/r12_pent5_rim_subtension_dichotomy.svg`](figures/r12_pent5_rim_subtension_dichotomy.svg) · [`Verifier`](verify/verify_pent5_dichotomy.py))*

### 2. Round 12 266-Bit Finite-Height `87v` Lens & `104v` Regular Tet (`min_deg = 4`) + Exhaustive `28v` Sharpness Theorems

| R12 Certified `104v` Zero-Deg-3 RegTet ($Z/D = 4.90\times 10^{-10}$, 266b `iv`) | R12 Certified `87v` Zero-Deg-3 Lens ($H/D = 2.50\times 10^{-10}$, 5/5 Z3 `iv`) |
| :---: | :---: |
| ![R12 Certified 104v RegTet Zero-Deg-3](figures/r12_104v_regtet_zerodeg3_certified.png) | ![R12 Certified 87v Lens Zero-Deg-3](figures/r12_87v_lens_zerodeg3_certified.png) |
| [`SVG`](figures/r12_104v_regtet_zerodeg3_certified.svg) · [`JSON`](examples/champions/polyhedron_104v_204f_regtet_zerodeg3_r12_finite_z_certified.json) · [`STL`](models/polyhedron_104v_204f_regtet_zerodeg3_r12_finite_z_certified_1to1_100mm.stl) | [`SVG`](figures/r12_87v_lens_zerodeg3_certified.svg) · [`JSON`](examples/champions/polyhedron_87v_170f_zerodeg3_r12_finite_z_certified.json) · [`STL`](models/polyhedron_87v_170f_zerodeg3_r12_finite_z_certified_1to1_100mm.stl) |

| R12 Sub-28v Exact Altitude-Circle & Half-Plane Obstructions | R12 Exhaustive Sub-28v Campaign Dashboard (2,530 + 800 + 43) |
| :---: | :---: |
| ![R12 Altitude-Circle Obstruction](figures/r12_altitude_circle_obstruction.png) | ![R12 Sub-28v Campaign Dashboard](figures/r12_sub28_campaign_dashboard.png) |
| [`SVG`](figures/r12_altitude_circle_obstruction.svg) | [`SVG`](figures/r12_sub28_campaign_dashboard.svg) |

### 3. Round 11 Tactile Dihedral (`101.5×`), `208v` Zero-Splitter Tet, Zero-Deg-3 `28v` Cap, & `150.000°` Sealing Theorems

![Round 11 1:1 True-Scale Super-Dome Evolution](figures/r11_evolution_1to1.png)
*(Vector version: [`figures/r11_evolution_1to1.svg`](figures/r11_evolution_1to1.svg))*

![Round 11 Tactile-Dihedral Comparison and Pareto Frontier](figures/r11_dihedral_comparison.png)
*(Vector version: [`figures/r11_dihedral_comparison.svg`](figures/r11_dihedral_comparison.svg))*

| R11 Super-Dome 220v (History, $Z/D = 1/4.884$, $2.018\times$ Vol) | R11 Zero-Splitter `54v` 208v Tet ($Z/D = 1/12.50$, $1.485\times$ Vol) |
| :---: | :---: |
| ![R11 Super-Dome 220v Polyhedron](figures/r11_superdome_zm2048_polyhedron_220v_3d.png) | ![R11 54v Zero-Splitter 208v Polyhedron](figures/r11_54v_nosplitter_208v_3d.png) |
| [`SVG`](figures/r11_superdome_zm2048_polyhedron_220v_3d.svg) · [`Cap 1:1`](figures/r11_superdome_zm2048_cap_57v_truescale.svg) · [`JSON`](examples/history/r11_polyhedron_220v_436f_ns8_r11_superdome_zm2048_certified.json) · [`STL`](models/polyhedron_220v_ns8_r11_superdome_zm2048_1to1_100mm.stl) | [`SVG`](figures/r11_54v_nosplitter_208v_3d.svg) · [`JSON`](examples/champions/polyhedron_208v_412f_r11_54v_nosplitter_zm08_certified.json) · [`STL`](models/polyhedron_208v_r11_54v_nosplitter_zm08_1to1_100mm.stl) |

![Round 11 Universal NS7 and 28v Zero-Deg-3 Cap](figures/r11_ns7_and_28v_zerodeg3_cap.png)
*(Vector version: [`figures/r11_ns7_and_28v_zerodeg3_cap.svg`](figures/r11_ns7_and_28v_zerodeg3_cap.svg) · [`JSON`](examples/champions/cap_28v_3rim_zerodeg3.json))*

![Round 11 87v Lens and 104v Regular Tet Zero-Deg-3 Champions](figures/r11_87v_lens_and_104v_regtet_zerodeg3.png)
*(Vector version: [`figures/r11_87v_lens_and_104v_regtet_zerodeg3.svg`](figures/r11_87v_lens_and_104v_regtet_zerodeg3.svg) · [`R11 87v History`](examples/history/r11_polyhedron_87v_170f_zerodeg3.json) · [`R11 104v History`](examples/history/r11_polyhedron_104v_204f_regtet_zerodeg3.json))*

![Round 11 Zero-Deg-3 Progression and Coupled Obstructions](figures/r11_smallv_progression_and_obstructions.png)
*(Vector version: [`figures/r11_smallv_progression_and_obstructions.svg`](figures/r11_smallv_progression_and_obstructions.svg))*

![Round 11 Attack A Inside-Out Obstruction Theorems A1-A2](figures/r11_attackA_insideout_obstruction.png)
*(Vector version: [`figures/r11_attackA_insideout_obstruction.svg`](figures/r11_attackA_insideout_obstruction.svg))*

![Round 11 Attack B 128.28 deg Swing-Door and Cantilever Detachment](figures/r11_attackB_swingdoor_and_detachment.png)
*(Vector version: [`figures/r11_attackB_swingdoor_and_detachment.svg`](figures/r11_attackB_swingdoor_and_detachment.svg))*

![R9 SNSF-Q86 2116v Closed 3D 151.848 deg Record](figures/r9_regtet_snsfq86_2116v_151deg.png)
*(Vector version: [`figures/r9_regtet_snsfq86_2116v_151deg.svg`](figures/r9_regtet_snsfq86_2116v_151deg.svg) · [`JSON`](examples/champions/polyhedron_2116v_4228f_regtet_snsfq86_k16d6_151deg.json))*

### 4. Earlier Flagship Galleries (Rounds 7–10)

| R10 Finite-Z `112v` Zero-Deg-3 RegTet (History, superseded by R12 `104v`) | R10 Finite-Z `94v` Zero-Deg-3 Lens (History, superseded by R12 `87v`) |
| :---: | :---: |
| ![R10 Finite-Z Certified 112v Regular Tetrahedron](figures/r10_112v_regtet_certified.png) | ![R10 Finite-Z Certified 94v Zero-Deg-3 Closed Lens](figures/r10_94v_zerodeg3_certified.png) |
| [`SVG`](figures/r10_112v_regtet_certified.svg) · [`JSON`](examples/history/r10_polyhedron_112v_220f_regtet_zerodeg3_r10_finite_z_certified.json) · [`STL`](models/polyhedron_112v_220f_regtet_zerodeg3_r10_finite_z_certified_1to1_100mm.stl) | [`SVG`](figures/r10_94v_zerodeg3_certified.svg) · [`JSON`](examples/history/r10_polyhedron_94v_184f_zerodeg3_r10_finite_z_certified.json) · [`STL`](models/polyhedron_94v_184f_zerodeg3_r10_finite_z_certified_1to1_100mm.stl) |

| R9 Max-Spread Physical 220v ($1/8.33, d/D=1/293, \theta_{\min}=1.06^\circ$) | R9 Fat-Angle Edge-Only F8 220v ($1/13.52, \theta_{\min}=2.17^\circ$) |
| :---: | :---: |
| ![R9 Physical zm12 220v Polyhedron](figures/r9_physical_zm12_polyhedron_220v_3d.png) | ![R9 Physical F8 220v Polyhedron](figures/r9_physical_f8_polyhedron_220v_3d.png) |
| [`SVG`](figures/r9_physical_zm12_polyhedron_220v_3d.svg) · [`JSON`](examples/champions/polyhedron_220v_436f_ns8_r9_physical_zm12_certified.json) · [`STL`](models/polyhedron_220v_ns8_r9_physical_zm12_1to1_100mm.stl) | [`SVG`](figures/r9_physical_f8_polyhedron_220v_3d.svg) · [`JSON`](examples/champions/polyhedron_220v_436f_f8_r9_physical_certified.json) · [`STL`](models/polyhedron_220v_f8_r9_physical_1to1_100mm.stl) |

| R9 Zero-`w_H2` `30v` Cap (History, superseded by R11 `28v`) | Smallest `28v / 51f` Purely Stacked Cap |
| :---: | :---: |
| ![R9 30v Zero-Deg-3 Cap](figures/r9_cap_30v_zerodeg3.png) | ![28-Vertex Purely Stacked 3-Rim Cap](figures/cap_28v_3rim_stacked.png) |
| [`SVG`](figures/r9_cap_30v_zerodeg3.svg) · [`JSON`](examples/history/r9_cap_30v_3rim_zerodeg3.json) | [`SVG`](figures/cap_28v_3rim_stacked.svg) · [`JSON`](examples/champions/cap_28v_3rim_stacked.json) |

| R8 Certified `97v` Zero-Deg-3 Lens ($H/D = 1/17,751$, ALL 5 Z3 `iv`) | R8 Certified `87v` Deg-3 Lens (History, superseded by R12 `87v` `d≥4`) |
| :---: | :---: |
| ![R8 Certified 97v Zero-Deg-3 Lens](figures/r8_lens_97v_zerodeg3_certified.png) | ![R8 Certified 87v Smallest Lens](figures/r8_lens_87v_certified.png) |
| [`SVG`](figures/r8_lens_97v_zerodeg3_certified.svg) · [`JSON`](examples/champions/polyhedron_97v_190f_zerodeg3_r8_finite_z_certified.json) · [`STL`](models/polyhedron_97v_190f_zerodeg3_r8_1to1_100mm.stl) | [`SVG`](figures/r8_lens_87v_certified.svg) · [`JSON`](examples/history/r8_polyhedron_87v_170f_lens_r8_finite_z_certified.json) · [`STL`](models/polyhedron_87v_170f_lens_r8_1to1_100mm.stl) |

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
(zero float64 screening). For macroscopic finite-height 3D and closed-polyhedron proofs,
[`verify/verify_r12_superdome.py`](verify/verify_r12_superdome.py),
[`verify/verify_pent5_dichotomy.py`](verify/verify_pent5_dichotomy.py),
[`verify/audit_r12_finite_z_87_104.py`](verify/audit_r12_finite_z_87_104.py),
[`verify/verify_r11_superdome.py`](verify/verify_r11_superdome.py),
[`verify/verify_r11_tactile.py`](verify/verify_r11_tactile.py),
[`verify/audit_r11_coupled.py`](verify/audit_r11_coupled.py),
[`verify/verify_r10_superdome.py`](verify/verify_r10_superdome.py),
[`verify/audit_r10_noncap_small_v.py`](verify/audit_r10_noncap_small_v.py),
[`verify/verify_r9_physical.py`](verify/verify_r9_physical.py),
[`verify/verify_r8_finite_z.py`](verify/verify_r8_finite_z.py),
[`verify/verify_onering_standalone.py`](verify/verify_onering_standalone.py), and
[`verify/verify_finite_z_standalone.py`](verify/verify_finite_z_standalone.py) perform
200-to-266-bit outward-rounded `mpmath.iv` Z3 CEGAR certification plus independent
high-precision exact 3D unfolding cross-checks.

### Quick Verification (stdlib only — ~132 seconds for all 109 JSONs)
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

# Verify flagship asymptotic champions (including Round 11 28v zero-deg-3 cap in ~2.5s!)
python verify/verify_all.py --full examples/champions/cap_28v_3rim_zerodeg3.json
python verify/verify_all.py --full examples/champions/cap_28v_3rim_stacked.json
python verify/verify_all.py --full examples/champions/cap_57v_6rim_s8_ultra_spread.json
python verify/verify_all.py --full examples/champions/cap_57v_3rim_s8_equil_spread.json
python verify/verify_all.py --full examples/champions/cap_54v_3rim_nosplitter_ns8_spread.json

# Round 11 Track 2: Full ZERO-float64 audit of 28v zero-deg-3 cap
python verify/audit_r11_coupled.py examples/champions/cap_28v_3rim_zerodeg3.json
```

### Macroscopic Finite-Height 200-to-266-Bit `mpmath.iv` Verification (`mpmath` + `numpy` + `z3-solver`)
Verifies exact 3D half-spaces, exact cap congruence / cap-to-3D matching, global
outward-rounded `mpmath.iv` Z3 CEGAR UNSAT directly at finite 3D coordinates
$Q_i \in \mathbb{Q}^3$, and 60/60+ independent high-precision exact 3D triangle-by-triangle
unfolding cross-checks:

```bash
pip install mpmath numpy z3-solver

# Round 12 Track 1: 196v Sub-200v Super-Dome World Record (Z_max/D = 0.2360 = 1/4.237, 0 fans, ~39s!) & Rim-Subtension Dichotomy (~2.4s)
python verify/verify_r12_superdome.py examples/champions/polyhedron_196v_ns7_r12_sub200_zm2360_certified.json --dps 65
python verify/verify_pent5_dichotomy.py

# Round 12 Track 2: 266-Bit Finite-Height Zero-Deg-3 World Records (104v RegTet ~26s! & 87v Lens ALL 5 Z3 + 60/60 300-dps full 3D!)
python verify/audit_r12_finite_z_87_104.py examples/champions/polyhedron_104v_204f_regtet_zerodeg3_r12_finite_z_certified.json
python verify/audit_r12_finite_z_87_104.py examples/champions/polyhedron_87v_170f_zerodeg3_r12_finite_z_certified.json

# Round 11 Track 4: 101.5x Tactile Dihedral, Lowest-kappa Pure-Edge, 208v Zero-Splitter Tet (~51s!), & 5.94x F8
python verify/verify_r11_tactile.py examples/champions/polyhedron_220v_436f_r11_ns8_tactile_zm09_certified.json
python verify/verify_r11_tactile.py examples/champions/polyhedron_220v_436f_r11_ns8_lowkappa_zm05_certified.json
python verify/verify_r11_tactile.py examples/champions/polyhedron_208v_412f_r11_54v_nosplitter_zm08_certified.json
python verify/verify_r11_tactile.py examples/champions/polyhedron_220v_436f_r11_f8_tactile_zm035_certified.json

# Round 10 Track 1 & Round 9 Track 2: Tactile Fat-1x, Max-Spread Physical, & Fat-Angle F8
python verify/verify_r10_superdome.py examples/champions/polyhedron_220v_436f_ns8_r10_tactile_fat1x_certified.json
python verify/verify_r9_physical.py examples/champions/polyhedron_220v_436f_f8_r9_physical_certified.json
python verify/verify_r9_physical.py examples/champions/polyhedron_220v_436f_ns8_r9_physical_zm12_certified.json

# Round 8 Track 1 & Track 3: Tallest Sub-100 97v Lens & Sub-165° "One Ring" Flagship 2
python verify/verify_r8_finite_z.py examples/champions/polyhedron_97v_190f_zerodeg3_r8_finite_z_certified.json
python verify/verify_onering_standalone.py examples/champions/polyhedron_flagship2_93v_364v_sub165_certified.json
```

---

## Repository Layout

```text
.
├── README.md                    # Overview, Master Record Holders, figures, verification guide
├── catalog.json                 # Auto-generated exact metrics table for all 109 verified JSONs
├── docs/
│   └── PROGRESSION.md           # Research chronicle (Rounds 0–12) + structural & obstruction theorems
├── models/                      # 1:1 true-scale 3D-printable STL/OBJ meshes & raw hairline paper-craft SVGs
│   ├── polyhedron_196v_ns7_r12_sub200_zm2360_1to1_100mm.{stl,obj}
│   ├── cap_51v_ns7_r12_sub200_zm2360_1to1_100mm.{stl,obj} + _100mm_raw_hairline.svg
│   ├── polyhedron_{87v_170f,104v_204f}_*_r12_finite_z_certified_1to1_100mm.{stl,obj}
│   ├── polyhedron_220v_r11_{ns8_tactile_zm09,ns8_lowkappa_zm05,f8_tactile_zm035}_1to1_100mm.{stl,obj}
│   ├── cap_57v_r11_{ns8_tactile_zm09,ns8_lowkappa_zm05,f8_tactile_zm035}_1to1_100mm.{stl,obj} + _raw_hairline.svg
│   ├── polyhedron_208v_r11_54v_nosplitter_zm08_1to1_100mm.{stl,obj}
│   └── ... (78 STL/OBJ meshes + 12 raw hairline SVGs)
├── verify/
│   ├── verify_all.py                    # Standalone 100% exact-Fraction + Z3 verifier (--quick / --full)
│   ├── verify_r12_superdome.py          # Round 12 216-bit mpmath.iv verifier (196v Sub-200 Super-Dome, 0 fans)
│   ├── verify_pent5_dichotomy.py        # Round 12 Rim-Subtension & Convex-Core Dichotomy verifier
│   ├── audit_r12_finite_z_87_104.py     # Round 12 266-bit mpmath.iv + 300-dps closed-3D auditor (87v & 104v)
│   ├── verify_r11_superdome.py          # Round 11 216-bit mpmath.iv verifier (>1/5 Super-Dome, Theorem 4)
│   ├── verify_r11_tactile.py            # Round 11 216-bit mpmath.iv verifier (101.5x Tactile, Low-kappa, 208v 0-Split, F8)
│   ├── audit_r11_coupled.py             # Round 11 ZERO-float64 + 300-dps closed-3D auditor (28v zero-deg-3)
│   ├── verify_r10_superdome.py          # Round 10 216-bit mpmath.iv verifier (Tactile Fat-1x & R10 baselines)
│   ├── audit_r10_noncap_small_v.py      # Round 10 266-bit mpmath.iv + 300-dps closed-3D auditor (94v & 112v)
│   ├── verify_r9_physical.py            # Round 9 216-bit mpmath.iv verifier (1/8.33 physical, 1/13.52 F8)
│   ├── verify_r8_finite_z.py            # Round 8 216/265-bit mpmath.iv verifier (97v lens + 1/9.10 baseline)
│   ├── certify_onering_iv.py            # Round 8 Anti-Wrapping Adaptive Edge-Crossing 200-bit iv certifier
│   ├── verify_onering_standalone.py     # Standalone verifier for Round 8 One Ring 220v/364v flagships
│   ├── certify_finite_s_v2.py           # Round 7 200-bit outward-rounded mpmath.iv finite-height certifier
│   └── verify_finite_z_standalone.py    # Round 7 standalone finite-height verifier
├── examples/
│   ├── champions/               # 51 flagship verified record holders (convex caps, closed 3D, finite-z, abstract)
│   └── history/                 # 58 verified historical stepping stones (Rounds 0–12)
└── figures/
    ├── render_figures.py        # Reproduces cap_28v_3rim_stacked and progression_pareto
    ├── progression_pareto.{png,svg}
    ├── r12_{vs_r11_superdome_comparison,pent5_rim_subtension_dichotomy}.{png,svg}
    ├── r12_sub200_zm2360_{polyhedron_196v_3d,cap_51v_truescale}.{png,svg}
    ├── r12_{104v_regtet_zerodeg3_certified,87v_lens_zerodeg3_certified}.{png,svg}
    ├── r12_{altitude_circle_obstruction,sub28_campaign_dashboard}.{png,svg}
    └── ... (64 matched .png + .svg publication figure pairs in total)
```

For the full round-by-round research chronicle, historical stepping stones, and
structural minimality/obstruction theorems (Rounds 0–12, including Round 12's
**Rim-Subtension & Convex-Core Dichotomy Theorem**, **Sub-200v `196v / 388f` `51v NS7`
Super-Dome Breakthrough (`Z_max/D = 1/4.237`, `0` Fans)**, **266-Bit Finite-Height
Certification of `87v` Lens & `104v` Regular Tet (`min_deg = 4`)**, and the **Three
Exact Sub-28v Obstruction Theorems — Altitude-Circle Dichotomy, Reflex-Corner Outer
Rim Pocket Escape, & `7v` Coupled-$H$ Upper-Reflex Half-Plane Incompatibility**), see
[`docs/PROGRESSION.md`](docs/PROGRESSION.md).
