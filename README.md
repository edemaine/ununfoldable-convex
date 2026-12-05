# Verified Counterexamples to Dürer's Conjecture

A curated, machine-verified archive of strictly convex triangulated open caps,
closed 3D polyhedra, and **1:1 true-scale 3D-printable / paper-craft models**
that admit **no non-overlapping edge unfolding** (counterexamples to Dürer's
conjecture), together with standalone **100% exact-rational (`Fraction`) + Z3**
and **200-to-265-bit outward-rounded interval-arithmetic (`mpmath.iv`)
finite-height** verifiers and publication-grade vector figures.

Every JSON example in `examples/` is stored with exact rational (or exact integer)
coordinates and verified with **zero float64 screening** by
[`verify/verify_all.py`](verify/verify_all.py) (and for macroscopic finite-height
3D certificates, [`verify/verify_r9_physical.py`](verify/verify_r9_physical.py),
[`verify/verify_r8_finite_z.py`](verify/verify_r8_finite_z.py),
[`verify/verify_onering_standalone.py`](verify/verify_onering_standalone.py), and
[`verify/verify_finite_z_standalone.py`](verify/verify_finite_z_standalone.py)).
All metrics in the tables below are auto-computed directly from the JSON files and
archived in [`catalog.json`](catalog.json).

![Verified Record Progression (Rounds 0–9)](figures/progression_pareto.png)
*(Vector version: [`figures/progression_pareto.svg`](figures/progression_pareto.svg))*

---

## Round 9 Highlights

- **Track 1 — Zero-Deg-3 Vertex-Count Records (`30v` Cap, `94v` Closed Lens, `112v` True Regular Tetrahedron):** Eliminating helper vertex `w_H2` completely via a **mirrored-`NS8` hub** placed directly inside `(r, l, B)` cuts all three zero-degree-3 ($\min\deg = 4$ everywhere) records simultaneously:
  - **Smallest Zero-Deg-3 3-Rim Cap (`-1v` vs. Round 5/6 `31v`):** [`cap_30v_3rim_zerodeg3.json`](examples/champions/cap_30v_3rim_zerodeg3.json) — **$V = 30$, $E = 84$, $F = 55$, $\min d_{\text{int}} = 4$**, all 1,485 exact concavity checks $> 0$, exact `Fraction` Z3 Mode B (`2.63s`) & Mode C (`4.12s`) UNSAT.
  - **Smallest Zero-Deg-3 Closed 3D Polyhedron (`-3v` vs. Round 5/8 `97v`):** [`polyhedron_94v_184f_zerodeg3.json`](examples/champions/polyhedron_94v_184f_zerodeg3.json) — **$V = 94$, $E = 276$, $F = 184$, $\min\deg = 4$ everywhere**, 16,744 exact 3D half-spaces $< 0$, all 5 Dual-Tree exact Z3 cases UNSAT + 60/60 300-digit exact 3D unfolding cross-checks. *(Round 8's `97v` lens remains in `champions/` as the smallest **finite-height certified** zero-deg-3 closed polyhedron at $H/D = 1/17,751$.)*
  - **Smallest Zero-Deg-3 True Regular Tetrahedron (`4 × 30v`):** [`polyhedron_112v_220f_regtet_zerodeg3.json`](examples/champions/polyhedron_112v_220f_regtet_zerodeg3.json) — **$V = 112$, $E = 330$, $F = 220$, $\min\deg = 4$**, exact $T_d$ 4-cap congruence, 23,980 exact 3D half-spaces $< 0$, Mode B/C Z3 UNSAT + 60/60 300-digit unfolding cross-checks.
- **Track 2 — Physical-3D "Hand-Holdable" One Ring & `Z_max/D = 1/5.27` (`2.003×` Vol) Domed Tetrahedron:** Guided by the exact **Finite-Height Angular Budget Law** ($G < A - K_3 - 120^\circ$) and **Correlated Base-Edge Crossing Lemma**, three landmark 216-bit (`65-dps`) outward-rounded `mpmath.iv` certified 220v / 436f regular tetrahedra (verified by [`verify/verify_r9_physical.py`](verify/verify_r9_physical.py) + 60/60 80-dps exact 3D unfolding cross-checks, with 1:1 100 mm STL/OBJ & raw hairline paper-craft SVGs in [`models/`](#11-true-scale-3d-printable--paper-craft-models-models)) shatter Round 8's `1/9.10` ceiling:
  - **Tallest Certified Finite-Height Counterexample ($1.73\times$ Round 8, $2.003\times$ Flat Tet Volume!):** [`polyhedron_220v_436f_ns8_r9_tall_domed_certified.json`](examples/champions/polyhedron_220v_436f_ns8_r9_tall_domed_certified.json) & [`cap_57v_ns8_r9_tall_domed_certified.json`](examples/champions/cap_57v_ns8_r9_tall_domed_certified.json) — **$Z_{\max}/D = 0.18980 = 1/5.27$**, **$\Theta_{\text{cap}} = 31.73^\circ$**, **$2.0035\times$** flat regular-tetrahedron volume, $\min\deg = 4$, 94,612 exact 3D half-spaces $< 0$.
  - **Hand-Holdable Physical-3D Champion (Strictly Dominates R8 `1/9.10` & R7 `1/25.97` on Height, Spread, AND $\theta_{\min}$!):** [`polyhedron_220v_436f_ns8_r9_physical_zm12_certified.json`](examples/champions/polyhedron_220v_436f_ns8_r9_physical_zm12_certified.json) & [`cap_57v_ns8_r9_physical_zm12_certified.json`](examples/champions/cap_57v_ns8_r9_physical_zm12_certified.json) — **$Z_{\max}/D = 0.12000 = 1/8.33$** ($1.613\times$ tet volume), **$d_{\min}/D = 1/293.4$**, **$\theta_{\min} = 1.0649^\circ$**, $\min\deg = 4$.
  - **Fat-Angle Pure Edge-Only Physical Champion (`0` Fan Clauses!):** [`polyhedron_220v_436f_f8_r9_physical_certified.json`](examples/champions/polyhedron_220v_436f_f8_r9_physical_certified.json) & [`cap_57v_f8_r9_physical_certified.json`](examples/champions/cap_57v_f8_r9_physical_certified.json) — **$Z_{\max}/D = 0.07395 = 1/13.52$** ($1.396\times$ tet volume), **$d_{\min}/D = 1/425.1$**, **$\theta_{\min} = 2.1665^\circ$**, certified with **0 vertex-fan witnesses** (`1,323` pure edge clauses, 43s standalone!).
- **Track 3 — `151.848°` Closed 3D Regular Tetrahedron (`SNSF-Q86`, Beats Even Open Cap Record!) + Exact `150.000°` Obstructions:**
  - **New All-Time Closed 3D & Open Cap Angle Record (`SNSF-Q86`, $k = 16, d = 6$):** Introducing the **2-tier multi-apex 3-rim gadget `SNSF-Q_{5k+6}`** (two interior collector apices $Q_L, Q_R$ with zero horizontal edges $T_j\text{--}T_{j+1}$ and asymmetric outer chevron) completely eliminates Round 8 `SNSF`'s $154.286^\circ$ internal apex ceiling and delivers **[`polyhedron_2116v_4228f_regtet_snsfq86_k16d6_151deg.json`](examples/champions/polyhedron_2116v_4228f_regtet_snsfq86_k16d6_151deg.json)** — **$V = 2,116$, $E = 6,342$, $F = 4,228$, $\min\deg = 4$**, **$\theta_{\max}^{3\text{D}} = 151.8485^\circ$** (**$\theta_{\max}^{\text{flat}} = 151.8474^\circ$** on its plain 3-rim equilateral `531v / 1,057f` cap — beating even Round 8's 99-rim open cap record `151.950°`!), with all **8,933,764** exact 3D half-spaces $< 0$ and global exact Z3 UNSAT! Also includes compact sibling **[`polyhedron_1156v_2308f_regtet_snsfq46_k8d2_153deg.json`](examples/champions/polyhedron_1156v_2308f_regtet_snsfq46_k8d2_153deg.json)** (**$153.6047^\circ$**, `2,661,124` half-spaces).
  - **Two Sharp `150.000°` Obstruction Theorems Proved:** The **Exact 3D Finite-Curvature Pocket-Wall Theorem** ($\angle_{3\text{D}}(a,m,b) > 180^\circ - \angle_{3\text{D}}(a,A,b) + K_b$, proving macroscopic 3D positive curvature strictly *raises* the pocket-wall floor above $150.000^\circ$) and the **Anti-Delaunay Stokes Curvature-Amplification Theorem** ($\sum_{\text{core}} \kappa / \sum_{\text{wall}} \kappa \le (\lambda^2 - 1)^{-1} < 1$, proving a 6–10 order-of-magnitude impossibility gap for sub-$150^\circ$ cascades, multi-spike rings, `SYM20`, and `GRID17`).

---

## Earlier Milestones (Rounds 4–8)

- **Round 8:** Macroscopic finite-height certification of both smallest closed lenses — `97v` zero-deg-3 at $H/D = 1/17,751$ ([`polyhedron_97v_190f_zerodeg3_r8_finite_z_certified.json`](examples/champions/polyhedron_97v_190f_zerodeg3_r8_finite_z_certified.json), within $1.33\times$ of its exact physical unfolding ceiling!) and `87v` overall at $H/D = 1.024 \times 10^{-12}$ ([`polyhedron_87v_170f_lens_r8_finite_z_certified.json`](examples/champions/polyhedron_87v_170f_lens_r8_finite_z_certified.json)) — plus `220v` regular tet at $Z_{\max}/D = 1/9.10$ (superseded in R9); sub-$165^\circ$ finite-height "One Ring" Flagship 2 ([`polyhedron_flagship2_93v_364v_sub165_certified.json`](examples/champions/polyhedron_flagship2_93v_364v_sub165_certified.json), $164.5905^\circ$, $Z_{\max}/D = 1/51.70$) & 1× printable `220v` Flagship 1B ($169.38^\circ$, $Z/D = 1/29.86$) / 1A ($167.84^\circ$); multi-rim open cap `MWF63` ([`cap_480v_99rim_6xmwf63_k15d6_151deg.json`](examples/champions/cap_480v_99rim_6xmwf63_k15d6_151deg.json), $151.9502^\circ$) & `SNSF34` closed 3D ($154.5560^\circ$, superseded in R9); and the $150.000^\circ$ Thales Disk + Polygon Angle-Sum Theorem.
- **Round 7:** First macroscopic finite-height 3D counterexamples ($Z_{\max}/D = 1/18.78$ and drawable $1/25.97$, both superseded in R9); ultra-spread 1× strictly convex champions reaching **$d_{\min}/D = 1/60.49$** (6-rim S8: [`cap_57v_6rim_s8_ultra_spread.json`](examples/champions/cap_57v_6rim_s8_ultra_spread.json)), **$1/101.12$** (3-rim equilateral flat-rim: [`cap_57v_3rim_s8_equil_spread.json`](examples/champions/cap_57v_3rim_s8_equil_spread.json)), **$\theta_{\min} = 2.5318^\circ$** ([`cap_57v_3rim_f8_max_thetamin.json`](examples/champions/cap_57v_3rim_f8_max_thetamin.json)), and first flat-rim 6-rim cap; diagonal-flipped `MWF31` (`154.06°`) & first sub-$160^\circ$ closed 3D polyhedron (`484v`, $158.34^\circ$).
- **Round 6:** Zero-splitter strictly convex pure-`edgeScore` caps ([`cap_54v_3rim_nosplitter_ns8_spread.json`](examples/champions/cap_54v_3rim_nosplitter_ns8_spread.json) at $54\text{v}, \min d_{\text{int}} = 4, d_{\min}/D = 1/396.0$ and [`cap_51v_6rim_nosplitter_barish7.json`](examples/champions/cap_51v_6rim_nosplitter_barish7.json) at $51\text{v}$); $6.0\times$-tighter `31v` zero-deg-3 cap polish (superseded by R9 `30v`); non-Barish abstract benchmarks (`42v` blind zero-deg-3, `22v` $1/49.8$ spread, `55v` Clamshell Open-Spiral); and four structural obstruction theorems.
- **Round 5:** Sub-100-vertex closed 3D lens polyhedra (`87v` & `97v`); two-point "One Ring" zero-deg-3 Pareto frontier; and plain 3-rim `158.33°` cap ([`cap_123v_3rim_158deg_zerodeg3.json`](examples/champions/cap_123v_3rim_158deg_zerodeg3.json)).
- **Round 4:** Smallest strictly convex 3-rim cap ([`cap_28v_3rim_stacked.json`](examples/champions/cap_28v_3rim_stacked.json), **28v / 51f**, purely stacked) and 3-digit pure-integer 2D grid champions ($\le 500$ for 3-rim, $\le 950$ for 6-rim).

---

## Master Record Holders

### Closed Strictly Convex 3D Polyhedra

| Record Category | File | $V$ | $E$ | $F$ | $\min\deg$ | Exact 3D Half-Spaces | $\theta_{\max}^{3\text{D}}$ | Height / Spread | Max $P / Z$ bits |
| :--- | :--- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| **Smallest Closed 3D Polyhedron** (R8 Finite-Z Cert, 28v+62v lens) | [`polyhedron_87v_170f_lens_r8_finite_z_certified.json`](examples/champions/polyhedron_87v_170f_lens_r8_finite_z_certified.json) | **87** | 255 | **170** | 3 | 14,280 | $179.9974^\circ$ | **$H/D = 1.02\times 10^{-12}$** (265b `iv`) | 149 / 398 |
| **Smallest Zero-Deg-3 Closed 3D** (R9, 30v+67v lens) | [`polyhedron_94v_184f_zerodeg3.json`](examples/champions/polyhedron_94v_184f_zerodeg3.json) | **94** | 276 | **184** | **4** | 16,744 | $179.7856^\circ$ | $\log_{10}(d/D) = -23.02$ | 92 / 435 |
| **Smallest Zero-Deg-3 Finite-Z Certified 3D** (R8, 31v+69v lens) | [`polyhedron_97v_190f_zerodeg3_r8_finite_z_certified.json`](examples/champions/polyhedron_97v_190f_zerodeg3_r8_finite_z_certified.json) | **97** | 285 | **190** | **4** | 17,860 | $178.1699^\circ$ | **$H/D = 1/17,751$** (216b `iv`) | 53 / 160 |
| **Smallest Zero-Deg-3 True Regular Tet** (R9, $4\times 30\text{v}$) | [`polyhedron_112v_220f_regtet_zerodeg3.json`](examples/champions/polyhedron_112v_220f_regtet_zerodeg3.json) | **112** | 330 | **220** | **4** | 23,980 | $179.5000^\circ$ | $\log_{10}(d/D) = -22.78$ | 387 / 359 |
| **Tallest Finite-Height Certified 3D** (R9, 2.003× Vol, 1:1 STL) | [`polyhedron_220v_436f_ns8_r9_tall_domed_certified.json`](examples/champions/polyhedron_220v_436f_ns8_r9_tall_domed_certified.json) | 220 | 654 | 436 | **4** | 94,612 | $178.6076^\circ$ | **$Z_{\max}/D = 1/5.27$** ($\Theta = 31.7^\circ$) | 39 / 41 |
| **Hand-Holdable Physical-3D Champion** (R9, 1.613× Vol, 1:1 STL) | [`polyhedron_220v_436f_ns8_r9_physical_zm12_certified.json`](examples/champions/polyhedron_220v_436f_ns8_r9_physical_zm12_certified.json) | 220 | 654 | 436 | **4** | 94,612 | $174.5575^\circ$ | **$Z/D = 1/8.33$**, **$d/D = 1/293$**, **$\theta_{\min}=1.06^\circ$** | 29 / 31 |
| **Fat-Angle Pure Edge-Only Physical 3D** (R9, 0 Fans, 1:1 STL) | [`polyhedron_220v_436f_f8_r9_physical_certified.json`](examples/champions/polyhedron_220v_436f_f8_r9_physical_certified.json) | 220 | 654 | 436 | 3 | 94,612 | $174.8303^\circ$ | **$Z/D = 1/13.52$**, **$d/D = 1/425$**, **$\theta_{\min}=2.17^\circ$** | 33 / 35 |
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
| **R9 Tallest Domed 220v RegTet (1:1, 2.003× Vol)** | [`STL`](models/polyhedron_220v_ns8_r9_tall_domed_1to1_100mm.stl) | [`OBJ`](models/polyhedron_220v_ns8_r9_tall_domed_1to1_100mm.obj) | — | [`polyhedron_220v_436f_ns8_r9_tall_domed_certified.json`](examples/champions/polyhedron_220v_436f_ns8_r9_tall_domed_certified.json) | $V=220, F=436, \min\deg=4$, **$Z_{\max}/D = 1/5.27$**, $\Theta_{\text{cap}} = 31.73^\circ$ |
| **R9 Tallest Domed 57v Open Cap (1:1)** | [`STL`](models/cap_57v_ns8_r9_tall_domed_1to1_100mm.stl) | [`OBJ`](models/cap_57v_ns8_r9_tall_domed_1to1_100mm.obj) | [`SVG`](models/cap_57v_ns8_r9_tall_domed_raw_hairline.svg) | [`cap_57v_ns8_r9_tall_domed_certified.json`](examples/champions/cap_57v_ns8_r9_tall_domed_certified.json) | $V=57, F=109, \min d_{\text{int}}=4$, **$Z_{\max}/D = 1/5.27$** |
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
| *R8 Historical 220v RegTet & 57v Cap (1/9.10)* | [`tet`](models/polyhedron_220v_436f_regular_tet_r8_1to1_100mm.stl) · [`cap`](models/cap_57v_ns8_r8_1to1_100mm.stl) | [`tet`](models/polyhedron_220v_436f_regular_tet_r8_1to1_100mm.obj) · [`cap`](models/cap_57v_ns8_r8_1to1_100mm.obj) | — | [`r8_polyhedron_220v_...json`](examples/history/r8_polyhedron_220v_436f_regular_tet_finite_z_certified.json) | *R8 baseline: $Z_{\max}/D = 1/9.10$, $d_{\min}/D = 1/546.7$* |
| *R7 Historical 220v Drawable / RegTet & Cap* | [`draw`](models/polyhedron_220v_drawable_tet_truescale_1to1.stl) · [`tet`](models/polyhedron_220v_regular_tet_truescale_1to1.stl) · [`cap`](models/cap_57v_finite_z_truescale_1to1.stl) | [`draw`](models/polyhedron_220v_drawable_tet_truescale_1to1.obj) · [`tet`](models/polyhedron_220v_regular_tet_truescale_1to1.obj) · [`cap`](models/cap_57v_finite_z_truescale_1to1.obj) | — | [`r7_polyhedron_220v_drawable...json`](examples/history/r7_polyhedron_220v_436f_drawable_tet_finite_z_certified.json) | *R7 baselines: $Z_{\max}/D = 1/25.97$ ($d/D=1/473$) & $1/18.78$* |

### Strictly Convex Open Caps

| Record Category | File | $V$ ($n_{\text{rim}}$) | $F$ | $\min d_{\text{int}}$ | Stacked? | $\theta_{\min}$ | $\theta_{\max}$ | $d_{\min}/D$ ($\log_{10}$) | $P / Z$ bits |
| :--- | :--- | ---: | ---: | ---: | :---: | ---: | ---: | ---: | ---: |
| **Smallest Strictly Convex 3-Rim Cap** | [`cap_28v_3rim_stacked.json`](examples/champions/cap_28v_3rim_stacked.json) | **28** (3) | **51** | 3 | **Yes** | $0.0000^\circ$ | $179.9942^\circ$ | $2.24\times 10^{-33}$ ($-32.65$) | 145 / 381 |
| **Smallest Zero-Deg-3 3-Rim Cap** (R9, zero-`w_H2` mirrored-NS8) | [`cap_30v_3rim_zerodeg3.json`](examples/champions/cap_30v_3rim_zerodeg3.json) | **30** (3) | **55** | **4** | No | $0.0000^\circ$ | $179.5000^\circ$ | $1.66\times 10^{-23}$ ($-22.78$) | 90 / 343 |
| **Smallest Zero-Splitter 6-Rim Cap** (Barish7, pure `edgeScore`) | [`cap_51v_6rim_nosplitter_barish7.json`](examples/champions/cap_51v_6rim_nosplitter_barish7.json) | **51** (6) | **94** | 3 | No | $0.0549^\circ$ | $179.4237^\circ$ | $1/483.1$ ($-2.68$) | 11 / 30 |
| **Smallest Zero-Splitter Zero-Deg-3 Cap** (3-Rim NS8) | [`cap_54v_3rim_nosplitter_ns8_spread.json`](examples/champions/cap_54v_3rim_nosplitter_ns8_spread.json) | **54** (3) | **103** | **4** | No | $0.2640^\circ$ | $179.4493^\circ$ | $1/396.0$ ($-2.60$) | **10 / 24** |
| **Tallest Finite-Height Certified Cap** (R9, $Z_{\max}/D = 1/5.27$) | [`cap_57v_ns8_r9_tall_domed_certified.json`](examples/champions/cap_57v_ns8_r9_tall_domed_certified.json) | 57 (3) | 109 | **4** | No | $0.1595^\circ$ | $178.6076^\circ$ | $1/2174$ ($-3.34$) | 27 / 39 |
| **Hand-Holdable Physical Finite-Height Cap** (R9, $Z/D = 1/8.33$) | [`cap_57v_ns8_r9_physical_zm12_certified.json`](examples/champions/cap_57v_ns8_r9_physical_zm12_certified.json) | 57 (3) | 109 | **4** | No | **$1.0649^\circ$** | $174.5575^\circ$ | **$1/293.4$ ($-2.47$)** | 25 / 29 |
| **Fat-Angle Pure Edge-Only Finite-Height Cap** (R9, $Z/D = 1/13.52$) | [`cap_57v_f8_r9_physical_certified.json`](examples/champions/cap_57v_f8_r9_physical_certified.json) | 57 (3) | 109 | 3 | No | **$2.1665^\circ$** | $174.8303^\circ$ | **$1/425.1$ ($-2.64$)** | 25 / 33 |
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

> **Note:** The caps below use **abstract positive curvature weights $\kappa_z > 0$** rather than curvatures induced by a concave height lift $Z$ (they are *not* strictly convex 3D polyhedral caps, though the 55v Clamshell Open-Spiral triangulation is independently verified to be flat-rim strictly concave-liftable). They serve as sharp geometric and combinatorial lower bounds; Round 9's **Anti-Delaunay Stokes Curvature-Amplification Theorem** quantifies the $\ge 1,960\times$ (6–10 order-of-magnitude) impossibility gap preventing strictly convex lifting of `abstract_cap_63v_9rim_140deg.json`.

| Benchmark Category | File | $V$ ($n_{\text{rim}}$) | $F$ | $\min d_{\text{int}}$ | Z3 Mode | $\theta_{\min}$ | $\theta_{\max}$ | $d_{\min}/D$ ($\log_{10}$) | $P$ bits |
| :--- | :--- | ---: | ---: | ---: | :---: | ---: | ---: | ---: | ---: |
| **Widest True-Scale `22v` Zero-Deg-3 Cap** (7.5× wider than R2) | [`abstract_cap_22v_4rim_spread_deg4.json`](examples/champions/abstract_cap_22v_4rim_spread_deg4.json) | **22** (4) | **38** | **4** | Mode B | $0.0317^\circ$ | $179.6091^\circ$ | **$1/49.8$ ($-1.70$)** | 14 |
| **100% Blind-Discovered Zero-Deg-3 3-Rim Cap** (Zero Barish Pockets) | [`abstract_cap_42v_3rim_blind_deg4.json`](examples/champions/abstract_cap_42v_3rim_blind_deg4.json) | **42** (3) | **79** | **4** | Mode B | $0.7777^\circ$ | $174.9207^\circ$ | **$1/153.3$ ($-2.19$)** | 14 |
| **Pocket-Free Clamshell Open-Spiral** (Flat-Rim Concave-Liftable Triangulation, Abstract Peak Weights) | [`abstract_cap_55v_4rim_clamshell_spiral.json`](examples/champions/abstract_cap_55v_4rim_clamshell_spiral.json) | 55 (4) | 104 | 3 | Mode B | **$1.0081^\circ$** | **$169.8937^\circ$** | $1/549.8$ ($-2.74$) | 14 |
| **Lowest Max Angle Overall (Abstract)** | [`abstract_cap_63v_9rim_140deg.json`](examples/champions/abstract_cap_63v_9rim_140deg.json) | 63 (9) | 115 | **4** | Mode A | $0.0017^\circ$ | **$140.2505^\circ$** | $1.10\times 10^{-9}$ ($-8.96$) | 20 |

---

## Flagship Visualizations

### 1. Round 9 Physical-3D "Hand-Holdable" Counterexamples ($Z_{\max}/D = 1/5.27$, $1/8.33$, $1/13.52$)
Side-by-side 1:1 true-scale progression from Round 8 (`1/9.10`) through Round 9's Fat-Angle Edge-Only F8 (`1/13.52`, $\theta_{\min}=2.17^\circ$), Hand-Holdable Physical NS8 (`1/8.33`, $d/D = 1/293$, $\theta_{\min}=1.06^\circ$), and Tallest Domed NS8 (`1/5.27`, **$2.003\times$** flat tet volume, $\Theta_{\text{cap}}=31.73^\circ$):

![Round 9 Physical-3D True-Scale Comparison](figures/r9_physical_comparison.png)
*(Vector version: [`figures/r9_physical_comparison.svg`](figures/r9_physical_comparison.svg))*

| Tallest Domed 220v RegTet ($Z/D = 1/5.27$, $2.003\times$ Vol) | Tallest Domed 57v Cap (1:1 True Scale) |
| :---: | :---: |
| ![R9 Tallest Domed 220v Polyhedron](figures/r9_tall_domed_polyhedron_220v_3d.png) | ![R9 Tallest Domed 57v Cap](figures/r9_tall_domed_cap_57v_truescale.png) |
| [`SVG`](figures/r9_tall_domed_polyhedron_220v_3d.svg) · [`JSON`](examples/champions/polyhedron_220v_436f_ns8_r9_tall_domed_certified.json) · [`STL`](models/polyhedron_220v_ns8_r9_tall_domed_1to1_100mm.stl) | [`SVG`](figures/r9_tall_domed_cap_57v_truescale.svg) · [`JSON`](examples/champions/cap_57v_ns8_r9_tall_domed_certified.json) · [`Hairline SVG`](models/cap_57v_ns8_r9_tall_domed_raw_hairline.svg) |

| Hand-Holdable Physical 220v ($1/8.33, d/D=1/293, \theta_{\min}=1.06^\circ$) | Fat-Angle Pure Edge-Only F8 220v ($1/13.52, \theta_{\min}=2.17^\circ$) |
| :---: | :---: |
| ![R9 Physical zm12 220v Polyhedron](figures/r9_physical_zm12_polyhedron_220v_3d.png) | ![R9 Physical F8 220v Polyhedron](figures/r9_physical_f8_polyhedron_220v_3d.png) |
| [`SVG`](figures/r9_physical_zm12_polyhedron_220v_3d.svg) · [`JSON`](examples/champions/polyhedron_220v_436f_ns8_r9_physical_zm12_certified.json) · [`STL`](models/polyhedron_220v_ns8_r9_physical_zm12_1to1_100mm.stl) | [`SVG`](figures/r9_physical_f8_polyhedron_220v_3d.svg) · [`JSON`](examples/champions/polyhedron_220v_436f_f8_r9_physical_certified.json) · [`STL`](models/polyhedron_220v_f8_r9_physical_1to1_100mm.stl) |

### 2. Round 9 All-Time Closed 3D Angle Record (`151.848°` `SNSF-Q86`) & Proved `150.000°` Obstructions
The 2-tier multi-apex `SNSF-Q86` closed 3D regular tetrahedron (`2,116v / 4,228f`, 8,933,764 exact half-spaces $< 0$) breaks below even Round 8's 99-rim open cap record (`151.950°`), while Escape Hatches 1 & 2 prove sharp obstructions locking both finite-curvature 3D pockets and strictly convex cascades/rings above `150.000°`:

![R9 SNSF-Q86 2116v Closed 3D 151.848 deg Record](figures/r9_regtet_snsfq86_2116v_151deg.png)
*(Vector version: [`figures/r9_regtet_snsfq86_2116v_151deg.svg`](figures/r9_regtet_snsfq86_2116v_151deg.svg) · [`JSON`](examples/champions/polyhedron_2116v_4228f_regtet_snsfq86_k16d6_151deg.json))*

![R9 Escape Hatches 1 and 2 Exact 150 deg Obstructions](figures/r9_eh1_eh2_obstructions.png)
*(Vector version: [`figures/r9_eh1_eh2_obstructions.svg`](figures/r9_eh1_eh2_obstructions.svg))*

### 3. Round 9 Zero-Deg-3 Vertex Records (`30v` Cap, `94v` Closed Lens, `112v` True RegTet) & Round 8 Certified Lenses (`97v` & `87v`)

| R9 Zero-`w_H2` `30v` Cap ($\min d_{\text{int}} = 4$) | R9 `94v` Zero-Deg-3 Closed Lens ($\min\deg = 4$) |
| :---: | :---: |
| ![R9 30v Zero-Deg-3 Cap](figures/r9_cap_30v_zerodeg3.png) | ![R9 94v Zero-Deg-3 Closed Lens](figures/r9_polyhedron_94v_zerodeg3.png) |
| [`SVG`](figures/r9_cap_30v_zerodeg3.svg) · [`JSON`](examples/champions/cap_30v_3rim_zerodeg3.json) | [`SVG`](figures/r9_polyhedron_94v_zerodeg3.svg) · [`JSON`](examples/champions/polyhedron_94v_184f_zerodeg3.json) |

| R9 `112v` True Regular Tetrahedron ($4 \times 30\text{v}$) | R8 Certified `97v` Zero-Deg-3 Lens ($H/D = 1/17,751$, ALL 5 Z3 `iv`) |
| :---: | :---: |
| ![R9 112v Zero-Deg-3 Regular Tetrahedron](figures/r9_polyhedron_112v_regtet_zerodeg3.png) | ![R8 Certified 97v Zero-Deg-3 Lens](figures/r8_lens_97v_zerodeg3_certified.png) |
| [`SVG`](figures/r9_polyhedron_112v_regtet_zerodeg3.svg) · [`JSON`](examples/champions/polyhedron_112v_220f_regtet_zerodeg3.json) | [`SVG`](figures/r8_lens_97v_zerodeg3_certified.svg) · [`JSON`](examples/champions/polyhedron_97v_190f_zerodeg3_r8_finite_z_certified.json) · [`STL`](models/polyhedron_97v_190f_zerodeg3_r8_1to1_100mm.stl) |

| R8 Certified `87v` Smallest Lens ($H/D = 1.02\times 10^{-12}$, ALL 5 Z3 `iv`) | Smallest `28v / 51f` Purely Stacked Cap |
| :---: | :---: |
| ![R8 Certified 87v Smallest Lens](figures/r8_lens_87v_certified.png) | ![28-Vertex Purely Stacked 3-Rim Cap](figures/cap_28v_3rim_stacked.png) |
| [`SVG`](figures/r8_lens_87v_certified.svg) · [`JSON`](examples/champions/polyhedron_87v_170f_lens_r8_finite_z_certified.json) · [`STL`](models/polyhedron_87v_170f_lens_r8_1to1_100mm.stl) | [`SVG`](figures/cap_28v_3rim_stacked.svg) · [`JSON`](examples/champions/cap_28v_3rim_stacked.json) |

### 4. Round 8 Sub-$165^\circ$ Finite-Height "One Ring" Flagships & Round 7 Ultra-Spread Gallery

| Flagship 2: $164.5905^\circ$ (`364v / 724f`, $Z_{\max}/D = 1/51.70$) | Flagship 1B: $169.3847^\circ$ (`220v / 436f`, $Z/D = 1/29.86, d/D = 1/660$) |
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
[`verify/verify_r9_physical.py`](verify/verify_r9_physical.py),
[`verify/verify_r8_finite_z.py`](verify/verify_r8_finite_z.py),
[`verify/verify_onering_standalone.py`](verify/verify_onering_standalone.py), and
[`verify/verify_finite_z_standalone.py`](verify/verify_finite_z_standalone.py) perform
200-to-265-bit outward-rounded `mpmath.iv` Z3 CEGAR certification plus independent
high-precision exact 3D unfolding cross-checks.

### Quick Verification (stdlib only — ~148 seconds for all 81 JSONs)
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

### Macroscopic Finite-Height 200-to-265-Bit `mpmath.iv` Verification (`mpmath` + `numpy` + `z3-solver`)
Verifies exact 3D half-spaces, exact cap congruence / cap-to-3D matching, global
outward-rounded `mpmath.iv` Z3 CEGAR UNSAT directly at finite 3D coordinates
$Q_i \in \mathbb{Q}^3$, and 60/60+ independent high-precision exact 3D triangle-by-triangle
unfolding cross-checks:

```bash
pip install mpmath numpy z3-solver

# Round 9 Track 2: Physical-3D Finite-Height Champions (~43s for F8, ~82s for Tall Domed 1/5.27!)
python verify/verify_r9_physical.py examples/champions/polyhedron_220v_436f_f8_r9_physical_certified.json
python verify/verify_r9_physical.py examples/champions/polyhedron_220v_436f_ns8_r9_tall_domed_certified.json
python verify/verify_r9_physical.py examples/champions/polyhedron_220v_436f_ns8_r9_physical_zm12_certified.json

# Round 8 Track 1: Certified 97v & 87v Closed Lenses (ALL 5 exact Z3 cases in 216/265-bit iv)
python verify/verify_r8_finite_z.py examples/champions/polyhedron_97v_190f_zerodeg3_r8_finite_z_certified.json
python verify/verify_r8_finite_z.py examples/champions/polyhedron_87v_170f_lens_r8_finite_z_certified.json

# Round 8 Track 3: Finite-Height Sub-165° / Sub-170° "One Ring" Flagships
python verify/verify_onering_standalone.py examples/champions/polyhedron_flagship1a_57v_220v_sub168_certified.json
python verify/verify_onering_standalone.py examples/champions/polyhedron_flagship1b_57v_220v_truescale169_certified.json
python verify/verify_onering_standalone.py examples/champions/polyhedron_flagship2_93v_364v_sub165_certified.json
```

---

## Repository Layout

```text
.
├── README.md                    # Overview, Master Record Holders, figures, verification guide
├── catalog.json                 # Auto-generated exact metrics table for all 81 verified JSONs
├── docs/
│   └── PROGRESSION.md           # Research chronicle (Rounds 0–9) + structural & obstruction theorems
├── models/                      # 1:1 true-scale 3D-printable STL/OBJ meshes & raw hairline paper-craft SVGs
│   ├── polyhedron_220v_ns8_r9_tall_domed_1to1_100mm.{stl,obj}
│   ├── cap_57v_ns8_r9_tall_domed_1to1_100mm.{stl,obj} + _raw_hairline.svg
│   ├── polyhedron_220v_ns8_r9_physical_zm12_1to1_100mm.{stl,obj}
│   ├── cap_57v_ns8_r9_physical_zm12_1to1_100mm.{stl,obj} + _raw_hairline.svg
│   ├── polyhedron_220v_f8_r9_physical_1to1_100mm.{stl,obj}
│   ├── cap_57v_f8_r9_physical_1to1_100mm.{stl,obj} + _raw_hairline.svg
│   ├── polyhedron_flagship{1a,1b,2}_*_truescale_1to1.{stl,obj}
│   ├── polyhedron_{87v,97v}_*_r8_1to1_100mm.{stl,obj}
│   └── ... (34 STL/OBJ meshes + 3 raw hairline SVGs)
├── verify/
│   ├── verify_all.py                    # Standalone 100% exact-Fraction + Z3 verifier (--quick / --full)
│   ├── verify_r9_physical.py            # Round 9 216-bit mpmath.iv verifier (1/5.27 tall, 1/8.33 physical, 1/13.52 F8)
│   ├── verify_r8_finite_z.py            # Round 8 216/265-bit mpmath.iv verifier (97v/87v lenses + 1/9.10 baseline)
│   ├── certify_onering_iv.py            # Round 8 Anti-Wrapping Adaptive Edge-Crossing 200-bit iv certifier
│   ├── verify_onering_standalone.py     # Standalone verifier for Round 8 One Ring 220v/364v flagships
│   ├── certify_finite_s_v2.py           # Round 7 200-bit outward-rounded mpmath.iv finite-height certifier
│   └── verify_finite_z_standalone.py    # Round 7 standalone finite-height verifier
├── examples/
│   ├── champions/               # 42 flagship verified record holders (convex caps, closed 3D, finite-z, abstract)
│   └── history/                 # 39 verified historical stepping stones (Rounds 0–9)
└── figures/
    ├── render_figures.py        # Reproduces cap_28v_3rim_stacked and progression_pareto
    ├── progression_pareto.{png,svg}
    ├── r9_physical_comparison.{png,svg}
    ├── r9_tall_domed_polyhedron_220v_3d.{png,svg}
    ├── r9_tall_domed_cap_57v_truescale.{png,svg}
    ├── r9_physical_zm12_polyhedron_220v_3d.{png,svg}
    ├── r9_physical_f8_polyhedron_220v_3d.{png,svg}
    ├── r9_regtet_snsfq86_2116v_151deg.{png,svg}
    ├── r9_eh1_eh2_obstructions.{png,svg}
    ├── r9_cap_30v_zerodeg3.{png,svg}
    ├── r9_polyhedron_94v_zerodeg3.{png,svg}
    ├── r9_polyhedron_112v_regtet_zerodeg3.{png,svg}
    └── ... (37 matched .png + .svg publication figure pairs in total)
```

For the full round-by-round research chronicle, historical stepping stones, and
structural minimality/obstruction theorems (Rounds 0–9, including the mirrored-`NS8`
zero-`w_H2` hub, the Two-Subcap Necessity Theorem, the Finite-Height Angular Budget Law
$G < A - K_3 - 120^\circ$, the Correlated Base-Edge Crossing Lemma, the `SNSF-Q_{5k+6}`
2-tier multi-apex family, the Exact 3D Finite-Curvature Pocket-Wall Theorem, and the
Anti-Delaunay Stokes Curvature-Amplification Theorem), see
[`docs/PROGRESSION.md`](docs/PROGRESSION.md).
