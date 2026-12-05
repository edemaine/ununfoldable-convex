# Verified Counterexamples to Dürer's Conjecture

A curated, machine-verified archive of strictly convex triangulated open caps,
closed 3D polyhedra, and **1:1 true-scale 3D-printable models** that admit **no
non-overlapping edge unfolding** (counterexamples to Dürer's conjecture), together
with standalone **100% exact-rational (`Fraction`) + Z3** and **200-to-265-bit
outward-rounded interval-arithmetic (`mpmath.iv`) finite-height** verifiers and
publication-grade vector figures.

Every JSON example in `examples/` is stored with exact rational (or exact integer)
coordinates and verified with **zero float64 screening** by
[`verify/verify_all.py`](verify/verify_all.py) (and for macroscopic finite-height
3D certificates, [`verify/verify_r8_finite_z.py`](verify/verify_r8_finite_z.py),
[`verify/verify_onering_standalone.py`](verify/verify_onering_standalone.py), and
[`verify/verify_finite_z_standalone.py`](verify/verify_finite_z_standalone.py)).
All metrics in the tables below are auto-computed directly from the JSON files and
archived in [`catalog.json`](catalog.json).

![Verified Record Progression (Rounds 0–8)](figures/progression_pareto.png)
*(Vector version: [`figures/progression_pareto.svg`](figures/progression_pareto.svg))*

---

## Round 8 Highlights

- **Track 1 — Doubling Macroscopic Finite Height ($Z_{\max}/D = 1/9.10$) & Certifying Both Smallest Closed Polyhedra (`97v` & `87v`) at Finite 3D Height:** Introducing Exact Reference Unfolding $U_0$, Zero-Winding Local Holonomy, Fan-Fixed-Point Cancellation, and Exact Telescoping Finite-Angle Pivots in [`verify/verify_r8_finite_z.py`](verify/verify_r8_finite_z.py) delivers three landmark finite-height certificates in outward-rounded `mpmath.iv` arithmetic:
  - **Tallest Certified Finite-Height Counterexample ($2.06\times$ Round 7!):** [`cap_57v_3rim_ns8_r8_finite_z_certified.json`](examples/champions/cap_57v_3rim_ns8_r8_finite_z_certified.json) & [`polyhedron_220v_436f_regular_tet_r8_finite_z_certified.json`](examples/champions/polyhedron_220v_436f_regular_tet_r8_finite_z_certified.json) — **$V = 220$, $F = 436$, $\min\deg = 4$**, exact $A_4$ symmetry, all **94,612** exact 3D half-spaces $< 0$, certified at **$Z_{\max}/D = 0.109901 = 1/9.10$** and **$d_{\min}/D = 1/546.7$** (216-bit `65-dps` `mpmath.iv` Z3 UNSAT + 60/60 independent 80-dps exact 3D unfolding cross-checks; 1:1 STL/OBJ in [`models/`](#11-true-scale-3d-printable-models-models)).
  - **Smallest Zero-Deg-3 Closed Polyhedron Certified at Finite Height:** [`polyhedron_97v_190f_zerodeg3_r8_finite_z_certified.json`](examples/champions/polyhedron_97v_190f_zerodeg3_r8_finite_z_certified.json) — **$V = 97$, $F = 190$, $\min\deg = 4$**, all **17,860** exact 3D half-spaces $< 0$, certified across **ALL 5 exact Z3 cases** ($C_+$ 1-piece, $C_-$ 1-piece, and 2-piece $AB, BC, CA$) in 216-bit `mpmath.iv` at **$H_{\text{total}}/D = 1/17,751$** ($s_{\text{top}} = 1/1000$, within $1.33\times$ of its exact physical unfolding ceiling at $s = 1/750$!).
  - **Smallest Closed Polyhedron Overall Certified at Finite Height:** [`polyhedron_87v_170f_lens_r8_finite_z_certified.json`](examples/champions/polyhedron_87v_170f_lens_r8_finite_z_certified.json) — **$V = 87$, $F = 170$**, all **14,280** exact 3D half-spaces $< 0$, certified across **ALL 5 exact Z3 cases** in 265-bit (`80-dps`) `mpmath.iv` at **$H_{\text{total}}/D = 1.024 \times 10^{-12}$** ($s_{\text{top}} = s_{\text{bot}} = 10^{-11}$).
- **Track 2 — First Sub-$155^\circ$ Closed 3D Polyhedron ($154.556^\circ$), Sub-$152^\circ$ Open Cap ($151.950^\circ$), & the $150.000^\circ$ Thales/Maxwell Barrier:**
  - **New Closed 3D Angle Record (`SNSF_{5k+4}` Family):** Introducing the symmetric 2-rim-apex diagonal-flipped 3-rim $k$-wall gadget `SNSF34` ($k = 6, d = 1$, exact analytic floor $180^\circ - 180^\circ/7 = 154.2857^\circ$ on a plain 3-rim triangle!) yields **[`polyhedron_868v_1732f_regtet_snsf34_154deg.json`](examples/champions/polyhedron_868v_1732f_regtet_snsf34_154deg.json)** — **$V = 868$, $F = 1,732$, $\min\deg = 4$**, **$\theta_{\max}^{3\text{D}} = 154.5560^\circ$** ($-3.78^\circ$ below Round 7's `484v` record!), with all **1,498,180** exact 3D half-spaces $< 0$.
  - **New Open Convex Cap Angle Record (`MWF63`, $k = 15, d = 6$):** Pushing hierarchical exact-Fraction multi-layer $k$-wall lifting yields **[`cap_480v_99rim_6xmwf63_k15d6_151deg.json`](examples/champions/cap_480v_99rim_6xmwf63_k15d6_151deg.json)** ($V = 480$, 99-rim, $F = 859$, $\min d_{\text{int}} = 4$, **$\theta_{\max} = 151.9502^\circ$**, $-28.05^\circ$ below $180^\circ$, all 409,743 exact concavity pairs verified) plus fast compact sibling **[`cap_300v_63rim_6xmwf39_k9d3_153deg.json`](examples/champions/cap_300v_63rim_6xmwf39_k9d3_153deg.json)** (**$\theta_{\max} = 153.2286^\circ$**).
  - **Sharp Geometric Theory:** Proves the **Thales Disk + Polygon Angle-Sum Theorem** (locking strictly convex multi-wall force-child caps at the $150.000^\circ$ floor — within $1.95^\circ$ of `MWF63`) and the **Maxwell Needle Escape Obstruction** explaining why the $140.25^\circ$ abstract benchmark [`abstract_cap_63v_9rim_140deg.json`](examples/champions/abstract_cap_63v_9rim_140deg.json) resists strictly convex lifting.
- **Track 3 — Finite-Height Sub-$165^\circ$ 1:1 3D-Printable "One Ring" Flagships:** Powered by the **Anti-Wrapping Adaptive Edge-Crossing Lemma** in [`verify/certify_onering_iv.py`](verify/certify_onering_iv.py) & [`verify/verify_onering_standalone.py`](verify/verify_onering_standalone.py) (200-bit `mpmath.iv` Z3 CEGAR + 60/60 200-digit exact 3D unfolding cross-checks):
  - **First Sub-$165^\circ$ Finite-Height Closed 3D Polyhedron (Flagship 2):** [`polyhedron_flagship2_93v_364v_sub165_certified.json`](examples/champions/polyhedron_flagship2_93v_364v_sub165_certified.json) & [`cap_flagship2_93v_364v_sub165_certified.json`](examples/champions/cap_flagship2_93v_364v_sub165_certified.json) — **$V = 364$, $F = 724$, $\min\deg = 4$**, **$\theta_{\max}^{3\text{D}} = 164.5905^\circ$**, **$Z_{\max}/D = 1/51.70$**, $d_{\min}/D = 1/1803$, 261,364 exact 3D half-spaces $< 0$.
  - **1× True-Scale Sub-$170^\circ$ Printable Flagship (Flagship 1B):** [`polyhedron_flagship1b_57v_220v_truescale169_certified.json`](examples/champions/polyhedron_flagship1b_57v_220v_truescale169_certified.json) & [`cap_flagship1b_57v_220v_truescale169_certified.json`](examples/champions/cap_flagship1b_57v_220v_truescale169_certified.json) — **$V = 220$, $F = 436$, $\min\deg = 4$**, **$\theta_{\max}^{3\text{D}} = 169.3847^\circ$**, **$\theta_{\min} = 0.5110^\circ$**, **$Z_{\max}/D = 1/29.86$**, **$d_{\min}/D = 1/660$**.
  - **Sub-$168^\circ$ Compact 220v Flagship (Flagship 1A):** [`polyhedron_flagship1a_57v_220v_sub168_certified.json`](examples/champions/polyhedron_flagship1a_57v_220v_sub168_certified.json) & [`cap_flagship1a_57v_220v_sub168_certified.json`](examples/champions/cap_flagship1a_57v_220v_sub168_certified.json) — **$V = 220$, $F = 436$, $\min\deg = 4$**, **$\theta_{\max}^{3\text{D}} = 167.8440^\circ$**, **$Z_{\max}/D = 1/48.93$**, $d_{\min}/D = 1/1430$.

---

## Earlier Milestones (Rounds 4–7)

- **Round 7:** First macroscopic finite-height 3D counterexamples at $Z_{\max}/D = 1/18.78$ and drawable companion at $Z_{\max}/D = 1/25.97, d_{\min}/D = 1/472.7$ ([`polyhedron_220v_436f_drawable_tet_finite_z_certified.json`](examples/champions/polyhedron_220v_436f_drawable_tet_finite_z_certified.json)); ultra-spread 1× strictly convex champions reaching **$d_{\min}/D = 1/60.49$** (6-rim S8: [`cap_57v_6rim_s8_ultra_spread.json`](examples/champions/cap_57v_6rim_s8_ultra_spread.json)), **$1/101.12$** (3-rim equilateral flat-rim: [`cap_57v_3rim_s8_equil_spread.json`](examples/champions/cap_57v_3rim_s8_equil_spread.json)), **$\theta_{\min} = 2.5318^\circ$** ([`cap_57v_3rim_f8_max_thetamin.json`](examples/champions/cap_57v_3rim_f8_max_thetamin.json)), and first flat-rim 6-rim cap; diagonal-flipped `MWF31` (`154.06°`) shattering the $157.50^\circ$ single-layer floor & first sub-$160^\circ$ closed 3D polyhedron (`484v`, $158.34^\circ$).
- **Round 6:** Zero-splitter strictly convex pure-`edgeScore` caps ([`cap_54v_3rim_nosplitter_ns8_spread.json`](examples/champions/cap_54v_3rim_nosplitter_ns8_spread.json) at $54\text{v}, \min d_{\text{int}} = 4, d_{\min}/D = 1/396.0$ and [`cap_51v_6rim_nosplitter_barish7.json`](examples/champions/cap_51v_6rim_nosplitter_barish7.json) at $51\text{v}$); $6.0\times$-tighter `31v` zero-deg-3 cap polish ($\kappa_{\max}/\kappa_{\min} = 3.96 \times 10^7$, $\theta_{\max} = 168.02^\circ$); non-Barish abstract benchmarks (`42v` blind zero-deg-3, `22v` $1/49.8$ spread, `55v` Clamshell Open-Spiral); and four structural obstruction theorems.
- **Round 5:** Sub-100-vertex closed 3D lens polyhedra (`87v / 170f`, $-68.5\%$ vs. Barish, and `97v / 190f`, $\min\deg = 4$, both upgraded to full finite-height `mpmath.iv` certification in Round 8); two-point "One Ring" zero-deg-3 Pareto frontier (`31v/97v` compact vs. `57v` 1× true-scale `< 170°`); and plain 3-rim `158.33°` cap ([`cap_123v_3rim_158deg_zerodeg3.json`](examples/champions/cap_123v_3rim_158deg_zerodeg3.json)).
- **Round 4:** Smallest strictly convex 3-rim cap ([`cap_28v_3rim_stacked.json`](examples/champions/cap_28v_3rim_stacked.json), **28v / 51f**, purely stacked) and 3-digit pure-integer 2D grid champions ($\le 500$ for 3-rim, $\le 950$ for 6-rim).

---

## Master Record Holders

### Closed Strictly Convex 3D Polyhedra

| Record Category | File | $V$ | $E$ | $F$ | $\min\deg$ | Exact 3D Half-Spaces | $\theta_{\max}^{3\text{D}}$ | Height / Spread | Max $P / Z$ bits |
| :--- | :--- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| **Smallest Closed 3D Polyhedron** (R8 Finite-Z Cert, 28v+62v lens) | [`polyhedron_87v_170f_lens_r8_finite_z_certified.json`](examples/champions/polyhedron_87v_170f_lens_r8_finite_z_certified.json) | **87** | 255 | **170** | 3 | 14,280 | $179.9974^\circ$ | **$H/D = 1.02\times 10^{-12}$** (265b `iv`) | 149 / 398 |
| **Smallest Zero-Deg-3 Closed 3D** (R8 Finite-Z Cert, 31v+69v lens) | [`polyhedron_97v_190f_zerodeg3_r8_finite_z_certified.json`](examples/champions/polyhedron_97v_190f_zerodeg3_r8_finite_z_certified.json) | **97** | 285 | **190** | **4** | 17,860 | $178.1699^\circ$ | **$H/D = 1/17,751$** (216b `iv`) | 53 / 160 |
| **Tallest Finite-Height Certified 3D** (R8, 216-bit `iv`, 1:1 STL) | [`polyhedron_220v_436f_regular_tet_r8_finite_z_certified.json`](examples/champions/polyhedron_220v_436f_regular_tet_r8_finite_z_certified.json) | 220 | 654 | 436 | **4** | 94,612 | $177.1863^\circ$ | **$Z_{\max}/D = 1/9.10$**, $d/D = 1/547$ | 39 / 41 |
| **Widest-Spread Finite-Height 3D** (R7, 200-bit `iv`, 1:1 STL) | [`polyhedron_220v_436f_drawable_tet_finite_z_certified.json`](examples/champions/polyhedron_220v_436f_drawable_tet_finite_z_certified.json) | 220 | 654 | 436 | **4** | 94,612 | $173.7526^\circ$ | **$Z_{\max}/D = 1/25.97$**, **$d/D = 1/473$** | 31 / 33 |
| **Lowest-Angle Finite-Height 3D** (R8 One Ring Flagship 2, 1:1 STL) | [`polyhedron_flagship2_93v_364v_sub165_certified.json`](examples/champions/polyhedron_flagship2_93v_364v_sub165_certified.json) | 364 | 1,086 | 724 | **4** | 261,364 | **$164.5905^\circ$** | **$Z_{\max}/D = 1/51.70$**, $d/D = 1/1803$ | 33 / 35 |
| **1× Printable Sub-170° Finite-Height 3D** (R8 Flagship 1B, 1:1 STL) | [`polyhedron_flagship1b_57v_220v_truescale169_certified.json`](examples/champions/polyhedron_flagship1b_57v_220v_truescale169_certified.json) | 220 | 654 | 436 | **4** | 94,612 | **$169.3847^\circ$** | **$Z_{\max}/D = 1/29.86$**, **$d/D = 1/660$** | 29 / 31 |
| **Compact Sub-168° Finite-Height 3D** (R8 Flagship 1A, 1:1 STL) | [`polyhedron_flagship1a_57v_220v_sub168_certified.json`](examples/champions/polyhedron_flagship1a_57v_220v_sub168_certified.json) | 220 | 654 | 436 | **4** | 94,612 | **$167.8440^\circ$** | **$Z_{\max}/D = 1/48.93$**, $d/D = 1/1430$ | 33 / 35 |
| **Lowest-Angle Closed 3D Overall** (R8, $4\times\text{SNSF34}$ RegTet) | [`polyhedron_868v_1732f_regtet_snsf34_154deg.json`](examples/champions/polyhedron_868v_1732f_regtet_snsf34_154deg.json) | 868 | 2,598 | 1,732 | **4** | **1,498,180** | **$154.5560^\circ$** | $\log_{10}(d/D) = -12.88$ | 335 / 313 |
| **Highest 2D-Spread Shallow Tet** (4×57v tet) | [`polyhedron_220v_436f_drawable_tet.json`](examples/champions/polyhedron_220v_436f_drawable_tet.json) | 220 | 654 | 436 | 3 | 94,612 | $176.2256^\circ$ | top $d/D = 1/120.5$ ($-2.08$) | **14** / 274 |
| *Baseline: Barish (2026) 4×71v tet* | *(from [`r0_barish_71v_3rim.json`](examples/history/r0_barish_71v_3rim.json))* | *276* | *822* | *548* | *3* | — | *$180.0000^\circ$* | *$\log_{10}(d/D) = -34.82$* | *169 / 297* |

### 1:1 True-Scale 3D-Printable Models (`models/`)

All meshes below are exported directly from the rigorously certified exact rational 3D coordinates $Q_i \in \mathbb{Q}^3$ with **zero exaggeration in $x, y, z$** (scaled uniformly to a 100 mm edge / rim diameter):

| Model | STL | OBJ | Certified Source JSON | Geometry |
| :--- | :---: | :---: | :--- | :--- |
| **R8 Tallest 220v Regular-Tet Polyhedron (1:1)** | [`polyhedron_220v_436f_regular_tet_r8_1to1_100mm.stl`](models/polyhedron_220v_436f_regular_tet_r8_1to1_100mm.stl) | [`polyhedron_220v_436f_regular_tet_r8_1to1_100mm.obj`](models/polyhedron_220v_436f_regular_tet_r8_1to1_100mm.obj) | [`polyhedron_220v_436f_regular_tet_r8_finite_z_certified.json`](examples/champions/polyhedron_220v_436f_regular_tet_r8_finite_z_certified.json) | $V=220, F=436, \min\deg=4$, **$Z_{\max}/D = 1/9.10$**, $d/D = 1/547$ |
| **R8 Tallest 57v Open Cap (1:1)** | [`cap_57v_ns8_r8_1to1_100mm.stl`](models/cap_57v_ns8_r8_1to1_100mm.stl) | [`cap_57v_ns8_r8_1to1_100mm.obj`](models/cap_57v_ns8_r8_1to1_100mm.obj) | [`cap_57v_3rim_ns8_r8_finite_z_certified.json`](examples/champions/cap_57v_3rim_ns8_r8_finite_z_certified.json) | $V=57, F=109, \min d_{\text{int}}=4$, **$Z_{\max}/D = 1/9.10$** |
| **R8 One Ring Sub-165° 364v Polyhedron (1:1)** | [`polyhedron_flagship2_93v_364v_sub165_truescale_1to1.stl`](models/polyhedron_flagship2_93v_364v_sub165_truescale_1to1.stl) | [`polyhedron_flagship2_93v_364v_sub165_truescale_1to1.obj`](models/polyhedron_flagship2_93v_364v_sub165_truescale_1to1.obj) | [`polyhedron_flagship2_93v_364v_sub165_certified.json`](examples/champions/polyhedron_flagship2_93v_364v_sub165_certified.json) | $V=364, F=724, \min\deg=4$, **$\theta_{\max}=164.59^\circ$**, $Z_{\max}/D = 1/51.7$ |
| **R8 One Ring Sub-165° 93v Open Cap (1:1)** | [`cap_flagship2_93v_364v_sub165_truescale_1to1.stl`](models/cap_flagship2_93v_364v_sub165_truescale_1to1.stl) | [`cap_flagship2_93v_364v_sub165_truescale_1to1.obj`](models/cap_flagship2_93v_364v_sub165_truescale_1to1.obj) | [`cap_flagship2_93v_364v_sub165_certified.json`](examples/champions/cap_flagship2_93v_364v_sub165_certified.json) | $V=93, F=181, \min d_{\text{int}}=4$, **$\theta_{\max}=164.59^\circ$**, $Z_{\max}/D = 1/51.7$ |
| **R8 One Ring 1× Sub-170° 220v Polyhedron (1:1)** | [`polyhedron_flagship1b_57v_220v_truescale169_truescale_1to1.stl`](models/polyhedron_flagship1b_57v_220v_truescale169_truescale_1to1.stl) | [`polyhedron_flagship1b_57v_220v_truescale169_truescale_1to1.obj`](models/polyhedron_flagship1b_57v_220v_truescale169_truescale_1to1.obj) | [`polyhedron_flagship1b_57v_220v_truescale169_certified.json`](examples/champions/polyhedron_flagship1b_57v_220v_truescale169_certified.json) | $V=220, F=436, \min\deg=4$, **$\theta_{\max}=169.38^\circ$**, $Z/D=1/29.9$, $d/D=1/660$ |
| **R8 One Ring Sub-168° 220v Polyhedron (1:1)** | [`polyhedron_flagship1a_57v_220v_sub168_truescale_1to1.stl`](models/polyhedron_flagship1a_57v_220v_sub168_truescale_1to1.stl) | [`polyhedron_flagship1a_57v_220v_sub168_truescale_1to1.obj`](models/polyhedron_flagship1a_57v_220v_sub168_truescale_1to1.obj) | [`polyhedron_flagship1a_57v_220v_sub168_certified.json`](examples/champions/polyhedron_flagship1a_57v_220v_sub168_certified.json) | $V=220, F=436, \min\deg=4$, **$\theta_{\max}=167.84^\circ$**, $Z_{\max}/D = 1/48.9$ |
| **R8 Certified 97v Zero-Deg-3 Lens (1:1)** | [`polyhedron_97v_190f_zerodeg3_r8_1to1_100mm.stl`](models/polyhedron_97v_190f_zerodeg3_r8_1to1_100mm.stl) | [`polyhedron_97v_190f_zerodeg3_r8_1to1_100mm.obj`](models/polyhedron_97v_190f_zerodeg3_r8_1to1_100mm.obj) | [`polyhedron_97v_190f_zerodeg3_r8_finite_z_certified.json`](examples/champions/polyhedron_97v_190f_zerodeg3_r8_finite_z_certified.json) | $V=97, F=190, \min\deg=4$, $H_{\text{total}}/D = 1/17,751$ |
| **R8 Certified 87v Smallest Lens (1:1)** | [`polyhedron_87v_170f_lens_r8_1to1_100mm.stl`](models/polyhedron_87v_170f_lens_r8_1to1_100mm.stl) | [`polyhedron_87v_170f_lens_r8_1to1_100mm.obj`](models/polyhedron_87v_170f_lens_r8_1to1_100mm.obj) | [`polyhedron_87v_170f_lens_r8_finite_z_certified.json`](examples/champions/polyhedron_87v_170f_lens_r8_finite_z_certified.json) | $V=87, F=170$, $H_{\text{total}}/D = 1.024\times 10^{-12}$ |
| **R7 Drawable-Tet 220v Polyhedron (1:1)** | [`polyhedron_220v_drawable_tet_truescale_1to1.stl`](models/polyhedron_220v_drawable_tet_truescale_1to1.stl) | [`polyhedron_220v_drawable_tet_truescale_1to1.obj`](models/polyhedron_220v_drawable_tet_truescale_1to1.obj) | [`polyhedron_220v_436f_drawable_tet_finite_z_certified.json`](examples/champions/polyhedron_220v_436f_drawable_tet_finite_z_certified.json) | $V=220, F=436, \min\deg=4$, $Z_{\max}/D = 1/25.97$, **$d_{\min}/D = 1/472.7$** |
| *R7 Historical 220v Regular-Tet & 57v Cap (1:1)* | [`tet`](models/polyhedron_220v_regular_tet_truescale_1to1.stl) · [`cap`](models/cap_57v_finite_z_truescale_1to1.stl) | [`tet`](models/polyhedron_220v_regular_tet_truescale_1to1.obj) · [`cap`](models/cap_57v_finite_z_truescale_1to1.obj) | [`r7_polyhedron_220v_...json`](examples/history/r7_polyhedron_220v_436f_regular_tet_finite_z_certified.json) | *R7 baseline: $Z_{\max}/D = 1/18.78$, $d_{\min}/D = 1/748.0$* |

### Strictly Convex Open Caps

| Record Category | File | $V$ ($n_{\text{rim}}$) | $F$ | $\min d_{\text{int}}$ | Stacked? | $\theta_{\min}$ | $\theta_{\max}$ | $d_{\min}/D$ ($\log_{10}$) | $P / Z$ bits |
| :--- | :--- | ---: | ---: | ---: | :---: | ---: | ---: | ---: | ---: |
| **Smallest Strictly Convex 3-Rim Cap** | [`cap_28v_3rim_stacked.json`](examples/champions/cap_28v_3rim_stacked.json) | **28** (3) | **51** | 3 | **Yes** | $0.0000^\circ$ | $179.9942^\circ$ | $2.24\times 10^{-33}$ ($-32.65$) | 145 / 381 |
| **Smallest Zero-Deg-3 3-Rim Cap** (R6 Polish, $\kappa_r=3.96\times 10^7$) | [`cap_31v_3rim_one_ring_zerodeg3.json`](examples/champions/cap_31v_3rim_one_ring_zerodeg3.json) | **31** (3) | **57** | **4** | No | $0.0000^\circ$ | $168.0213^\circ$ | $4.48\times 10^{-13}$ ($-12.35$) | 47 / 47 |
| **Smallest Zero-Splitter 6-Rim Cap** (Barish7, pure `edgeScore`) | [`cap_51v_6rim_nosplitter_barish7.json`](examples/champions/cap_51v_6rim_nosplitter_barish7.json) | **51** (6) | **94** | 3 | No | $0.0549^\circ$ | $179.4237^\circ$ | $1/483.1$ ($-2.68$) | 11 / 30 |
| **Smallest Zero-Splitter Zero-Deg-3 Cap** (3-Rim NS8) | [`cap_54v_3rim_nosplitter_ns8_spread.json`](examples/champions/cap_54v_3rim_nosplitter_ns8_spread.json) | **54** (3) | **103** | **4** | No | $0.2640^\circ$ | $179.4493^\circ$ | $1/396.0$ ($-2.60$) | **10 / 24** |
| **Tallest Finite-Height Certified Cap** (R8, $Z_{\max}/D = 1/9.10$) | [`cap_57v_3rim_ns8_r8_finite_z_certified.json`](examples/champions/cap_57v_3rim_ns8_r8_finite_z_certified.json) | 57 (3) | 109 | **4** | No | $0.3224^\circ$ | $177.1863^\circ$ | $1/546.7$ ($-2.74$) | 23 / 39 |
| **Widest-Spread Finite-Height Certified Cap** (R7, $Z_{\max}/D = 1/25.97$) | [`cap_57v_3rim_ns8_drawable_finite_z_certified.json`](examples/champions/cap_57v_3rim_ns8_drawable_finite_z_certified.json) | 57 (3) | 109 | **4** | No | $0.5938^\circ$ | $173.7526^\circ$ | **$1/472.7$ ($-2.67$)** | 21 / 31 |
| **Lowest-Angle Finite-Height Cap** (R8 Flagship 2, $Z_{\max}/D = 1/51.70$) | [`cap_flagship2_93v_364v_sub165_certified.json`](examples/champions/cap_flagship2_93v_364v_sub165_certified.json) | 93 (3) | 181 | **4** | No | $0.2554^\circ$ | **$164.5905^\circ$** | $1/1803.6$ ($-3.26$) | 25 / 33 |
| **1× Printable Sub-170° Finite-Height Cap** (R8 Flagship 1B, $Z/D=1/29.86$) | [`cap_flagship1b_57v_220v_truescale169_certified.json`](examples/champions/cap_flagship1b_57v_220v_truescale169_certified.json) | 57 (3) | 109 | **4** | No | $0.5110^\circ$ | **$169.3847^\circ$** | $1/660.6$ ($-2.82$) | 23 / 29 |
| **Compact Sub-168° Finite-Height Cap** (R8 Flagship 1A, $Z/D=1/48.93$) | [`cap_flagship1a_57v_220v_sub168_certified.json`](examples/champions/cap_flagship1a_57v_220v_sub168_certified.json) | 57 (3) | 109 | **4** | No | $0.2238^\circ$ | **$167.8440^\circ$** | $1/1430.7$ ($-3.16$) | 23 / 33 |
| **Lowest Max Angle Overall** (R8, 99-Rim, $6\times\text{MWF63}$, $k=15, d=6$) | [`cap_480v_99rim_6xmwf63_k15d6_151deg.json`](examples/champions/cap_480v_99rim_6xmwf63_k15d6_151deg.json) | 480 (99) | 859 | **4** | No | $0.0000^\circ$ | **$151.9502^\circ$** | $6.93\times 10^{-28}$ ($-27.16$) | 200 / 667 |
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

> **Note:** The caps below use **abstract positive curvature weights $\kappa_z > 0$** rather than curvatures induced by a concave height lift $Z$ (they are *not* strictly convex 3D polyhedral caps, though the 55v Clamshell Open-Spiral triangulation is independently verified to be flat-rim strictly concave-liftable). They serve as sharp geometric and combinatorial lower bounds; Round 8's **Maxwell Needle Escape Obstruction** explains why `abstract_cap_63v_9rim_140deg.json` breaks the $150.000^\circ$ strictly convex multi-wall barrier only via non-liftable abstract weights.

| Benchmark Category | File | $V$ ($n_{\text{rim}}$) | $F$ | $\min d_{\text{int}}$ | Z3 Mode | $\theta_{\min}$ | $\theta_{\max}$ | $d_{\min}/D$ ($\log_{10}$) | $P$ bits |
| :--- | :--- | ---: | ---: | ---: | :---: | ---: | ---: | ---: | ---: |
| **Widest True-Scale `22v` Zero-Deg-3 Cap** (7.5× wider than R2) | [`abstract_cap_22v_4rim_spread_deg4.json`](examples/champions/abstract_cap_22v_4rim_spread_deg4.json) | **22** (4) | **38** | **4** | Mode B | $0.0317^\circ$ | $179.6091^\circ$ | **$1/49.8$ ($-1.70$)** | 14 |
| **100% Blind-Discovered Zero-Deg-3 3-Rim Cap** (Zero Barish Pockets) | [`abstract_cap_42v_3rim_blind_deg4.json`](examples/champions/abstract_cap_42v_3rim_blind_deg4.json) | **42** (3) | **79** | **4** | Mode B | $0.7777^\circ$ | $174.9207^\circ$ | **$1/153.3$ ($-2.19$)** | 14 |
| **Pocket-Free Clamshell Open-Spiral** (Flat-Rim Concave-Liftable Triangulation, Abstract Peak Weights) | [`abstract_cap_55v_4rim_clamshell_spiral.json`](examples/champions/abstract_cap_55v_4rim_clamshell_spiral.json) | 55 (4) | 104 | 3 | Mode B | **$1.0081^\circ$** | **$169.8937^\circ$** | $1/549.8$ ($-2.74$) | 14 |
| **Lowest Max Angle Overall (Abstract)** | [`abstract_cap_63v_9rim_140deg.json`](examples/champions/abstract_cap_63v_9rim_140deg.json) | 63 (9) | 115 | **4** | Mode A | $0.0017^\circ$ | **$140.2505^\circ$** | $1.10\times 10^{-9}$ ($-8.96$) | 20 |

---

## Flagship Visualizations

### 1. Round 8 Macroscopic Finite-Height Push ($Z_{\max}/D = 1/9.10$) & Certified `97v` / `87v` Lenses
Doubling Round 7's macroscopic height to **$Z_{\max}/D = 0.109901 = 1/9.10$** (`220v / 436f` Regular Tet, $\min\deg = 4$, $d_{\min}/D = 1/546.7$) and certifying ALL 5 Z3 cases in outward-rounded `mpmath.iv` on both the **97v zero-deg-3 lens** ($H_{\text{total}}/D = 1/17,751$) and the **87v smallest closed polyhedron** ($H_{\text{total}}/D = 1.024 \times 10^{-12}$):

| R8 57v Cap ($Z_{\max}/D = 1/9.10$, 1:1 True Scale) | R8 220v Regular-Tet Polyhedron ($Z_{\max}/D = 1/9.10$, 1:1 Scale) |
| :---: | :---: |
| ![R8 57v Finite-Height Cap 1/9.10](figures/r8_finite_z_cap_57v_truescale.png) | ![R8 220v Regular-Tet Polyhedron 1/9.10](figures/r8_finite_z_polyhedron_220v_tet_3d.png) |
| [`SVG`](figures/r8_finite_z_cap_57v_truescale.svg) · [`JSON`](examples/champions/cap_57v_3rim_ns8_r8_finite_z_certified.json) · [`STL`](models/cap_57v_ns8_r8_1to1_100mm.stl) | [`SVG`](figures/r8_finite_z_polyhedron_220v_tet_3d.svg) · [`JSON`](examples/champions/polyhedron_220v_436f_regular_tet_r8_finite_z_certified.json) · [`STL`](models/polyhedron_220v_436f_regular_tet_r8_1to1_100mm.stl) |

| R8 Certified 97v Zero-Deg-3 Lens ($H/D = 1/17,751$, ALL 5 Z3 `iv`) | R8 Certified 87v Smallest Lens ($H/D = 1.02\times 10^{-12}$, ALL 5 Z3 `iv`) |
| :---: | :---: |
| ![R8 Certified 97v Zero-Deg-3 Lens](figures/r8_lens_97v_zerodeg3_certified.png) | ![R8 Certified 87v Smallest Lens](figures/r8_lens_87v_certified.png) |
| [`SVG`](figures/r8_lens_97v_zerodeg3_certified.svg) · [`JSON`](examples/champions/polyhedron_97v_190f_zerodeg3_r8_finite_z_certified.json) · [`STL`](models/polyhedron_97v_190f_zerodeg3_r8_1to1_100mm.stl) | [`SVG`](figures/r8_lens_87v_certified.svg) · [`JSON`](examples/champions/polyhedron_87v_170f_lens_r8_finite_z_certified.json) · [`STL`](models/polyhedron_87v_170f_lens_r8_1to1_100mm.stl) |

### 2. Round 8 Sub-$155^\circ$ Closed 3D Polyhedron ($154.556^\circ$) & Sub-$152^\circ$ Open Cap ($151.950^\circ$)
The symmetric 2-rim-apex `SNSF34` gadget breaks $155^\circ$ on a closed 3D strictly convex polyhedron (**$154.5560^\circ$**, `868v / 1,732f`, 1,498,180 exact 3D half-spaces), while deep `MWF63` ($k = 15, d = 6$) pushes strictly convex open caps to **$151.9502^\circ$** — within $1.95^\circ$ of the proven $150.000^\circ$ Thales Disk / Polygon Angle-Sum barrier:

| Closed 3D Record: $154.5560^\circ$ (`868v / 1,732f`, $4\times\text{SNSF34}$) | Open Cap Record: $151.9502^\circ$ (`480v / 859f`, $6\times\text{MWF63}$) |
| :---: | :---: |
| ![R8 868v Closed 3D 154.56 deg Polyhedron](figures/r8_polyhedron_868v_regtet_154deg.png) | ![R8 480v 99-Rim 151.95 deg Cap](figures/r8_cap_480v_mwf63_151deg.png) |
| [`SVG`](figures/r8_polyhedron_868v_regtet_154deg.svg) · [`JSON`](examples/champions/polyhedron_868v_1732f_regtet_snsf34_154deg.json) | [`SVG`](figures/r8_cap_480v_mwf63_151deg.svg) · [`JSON`](examples/champions/cap_480v_99rim_6xmwf63_k15d6_151deg.json) |

### 3. Round 8 Finite-Height Sub-$165^\circ$ & 1× Printable "One Ring" Flagships
Certified in 200-bit `mpmath.iv` via the Anti-Wrapping Adaptive Edge-Crossing Lemma and exported as 1:1 3D-printable `.stl` / `.obj` models:

| Flagship 2: $164.5905^\circ$ (`364v / 724f`, $Z_{\max}/D = 1/51.70$) | Flagship 1B: $169.3847^\circ$ (`220v / 436f`, $Z/D = 1/29.86, d/D = 1/660$) |
| :---: | :---: |
| ![R8 One Ring Flagship 2 Sub-165 deg](figures/r8_onering_flagship2_93v_sub165.png) | ![R8 One Ring Flagship 1B 169 deg](figures/r8_onering_flagship1b_57v_169deg.png) |
| [`SVG`](figures/r8_onering_flagship2_93v_sub165.svg) · [`JSON`](examples/champions/polyhedron_flagship2_93v_364v_sub165_certified.json) · [`STL`](models/polyhedron_flagship2_93v_364v_sub165_truescale_1to1.stl) | [`SVG`](figures/r8_onering_flagship1b_57v_169deg.svg) · [`JSON`](examples/champions/polyhedron_flagship1b_57v_220v_truescale169_certified.json) · [`STL`](models/polyhedron_flagship1b_57v_220v_truescale169_truescale_1to1.stl) |

![R8 One Ring 3D Regular Tetrahedra and Finite-Height Pareto Frontier](figures/r8_onering_tet3d_and_pareto.png)
*(Vector version: [`figures/r8_onering_tet3d_and_pareto.svg`](figures/r8_onering_tet3d_and_pareto.svg))*

### 4. Round 7 Ultra-Spread 1× True-Scale Champions Gallery ($d_{\min}/D$ up to $1/60.49$, $\theta_{\min}$ up to $2.53^\circ$)
All nine Round 7 true-scale strictly convex champions ($\kappa = \kappa(Z)$, exact `Fraction` Mode-A pure `edgeScore` Z3 UNSAT) rendered at 1× scale with zero zoom insets:

![Round 7 Ultra-Spread 1x Champions Gallery](figures/r7_ultra_spread_gallery_1x.png)
*(Vector version: [`figures/r7_ultra_spread_gallery_1x.svg`](figures/r7_ultra_spread_gallery_1x.svg))*

### 5. Round 6 Zero-Splitter Cap (`54v`), Abstract Benchmarks, & Smallest Cap (`28v → 87v`)

| Strictly Convex: Zero-Splitter `54v` NS8 ($d_{\min}/D = 1/396$) | Abstract (Blind): `42v` 3-Rim Zero-Deg-3 ($d_{\min}/D = 1/153$) |
| :---: | :---: |
| ![54v Zero-Splitter Zero-Deg-3 NS8 Cap](figures/cap_54v_3rim_nosplitter_ns8_spread.png) | ![42v Blind-Discovered Zero-Deg-3 3-Rim Cap](figures/abstract_cap_42v_3rim_blind_deg4.png) |
| [`SVG`](figures/cap_54v_3rim_nosplitter_ns8_spread.svg) · [`JSON`](examples/champions/cap_54v_3rim_nosplitter_ns8_spread.json) | [`SVG`](figures/abstract_cap_42v_3rim_blind_deg4.svg) · [`JSON`](examples/champions/abstract_cap_42v_3rim_blind_deg4.json) |

| Abstract (Spread): `22v` 4-Rim Zero-Deg-3 ($d_{\min}/D = 1/49.8$) | Abstract (Open-Spiral): `55v` 3-Clamshell ($\theta_{\max} = 169.89^\circ$) |
| :---: | :---: |
| ![22v 4-Rim Spread Champion](figures/abstract_cap_22v_4rim_spread_deg4.png) | ![55v 3-Clamshell Open-Spiral Cap](figures/abstract_cap_55v_4rim_clamshell_spiral.png) |
| [`SVG`](figures/abstract_cap_22v_4rim_spread_deg4.svg) · [`JSON`](examples/champions/abstract_cap_22v_4rim_spread_deg4.json) | [`SVG`](figures/abstract_cap_55v_4rim_clamshell_spiral.svg) · [`JSON`](examples/champions/abstract_cap_55v_4rim_clamshell_spiral.json) |

![28-Vertex Purely Stacked 3-Rim Cap](figures/cap_28v_3rim_stacked.png)
*(Vector version: [`figures/cap_28v_3rim_stacked.svg`](figures/cap_28v_3rim_stacked.svg) · [`JSON`](examples/champions/cap_28v_3rim_stacked.json) · Certified 3D Lens [`JSON`](examples/champions/polyhedron_87v_170f_lens_r8_finite_z_certified.json))*

---

## Independent Verification

[`verify/verify_all.py`](verify/verify_all.py) is completely standalone and performs
**100% exact Python `fractions.Fraction` / arbitrary-precision LCM integer arithmetic**
(zero float64 screening). For macroscopic finite-height 3D proofs,
[`verify/verify_r8_finite_z.py`](verify/verify_r8_finite_z.py),
[`verify/verify_onering_standalone.py`](verify/verify_onering_standalone.py), and
[`verify/verify_finite_z_standalone.py`](verify/verify_finite_z_standalone.py) perform
200-to-265-bit outward-rounded `mpmath.iv` Z3 CEGAR certification plus independent
high-precision exact 3D unfolding cross-checks.

### Quick Verification (stdlib only — ~100 seconds for all 69 JSONs)
Verifies manifold topology (Euler characteristic), strict CCW orientation, all
$F(V - 3)$ exact global strict concavity inequalities (including all 409,743 pairs
of `480v` `MWF63`), all $F(V - 3)$ exact 3D strict half-space inequalities (including
all 1,498,180 half-spaces of the `868v` `SNSF34` polyhedron and exact 4-cap $A_4/T_d$
congruence), positive exact Gaussian curvatures $\kappa_z > 0$, and reproduces
[`catalog.json`](catalog.json):

```bash
python verify/verify_all.py --quick
python verify/verify_all.py --quick --write-catalog catalog.json
```

### Full Exact-Fraction Z3 Verification (stdlib + `z3-solver`)
Additionally proves via exact-`Fraction` Z3 CEGAR that **zero** rim-rooted spanning
cut forests survive first-order overlap witnesses:

```bash
pip install z3-solver

# Verify flagship asymptotic champions
python verify/verify_all.py --full examples/champions/cap_57v_6rim_s8_ultra_spread.json
python verify/verify_all.py --full examples/champions/cap_57v_3rim_s8_equil_spread.json
python verify/verify_all.py --full examples/champions/cap_57v_3rim_f8_max_thetamin.json
python verify/verify_all.py --full examples/champions/cap_54v_3rim_nosplitter_ns8_spread.json
python verify/verify_all.py --full examples/champions/cap_28v_3rim_stacked.json
```

### Macroscopic Finite-Height 200-to-265-Bit `mpmath.iv` Verification (`mpmath` + `numpy` + `z3-solver`)
Verifies exact 3D half-spaces, exact cap congruence / cap-to-3D matching, global
outward-rounded `mpmath.iv` Z3 CEGAR UNSAT directly at finite 3D coordinates
$Q_i \in \mathbb{Q}^3$, and 60/60+ independent high-precision exact 3D triangle-by-triangle
unfolding cross-checks (add `--skip-z3` for ~1s geometry + `mpmath.iv` setup check):

```bash
pip install mpmath numpy z3-solver

# Round 8 Track 1: 220v Regular Tet (Z_max/D = 1/9.10, ~93s) & 97v/87v Certified Lenses
python verify/verify_r8_finite_z.py examples/champions/polyhedron_220v_436f_regular_tet_r8_finite_z_certified.json
python verify/verify_r8_finite_z.py examples/champions/polyhedron_97v_190f_zerodeg3_r8_finite_z_certified.json
python verify/verify_r8_finite_z.py examples/champions/polyhedron_87v_170f_lens_r8_finite_z_certified.json

# Round 8 Track 3: Finite-Height "One Ring" Flagships (~37s for Flagship 1A!)
python verify/verify_onering_standalone.py examples/champions/polyhedron_flagship1a_57v_220v_sub168_certified.json
python verify/verify_onering_standalone.py examples/champions/polyhedron_flagship1b_57v_220v_truescale169_certified.json
python verify/verify_onering_standalone.py examples/champions/polyhedron_flagship2_93v_364v_sub165_certified.json

# Round 7 Track 1: Drawable Finite-Height Companion (d_min/D = 1/472.7)
python verify/verify_finite_z_standalone.py examples/champions/polyhedron_220v_436f_drawable_tet_finite_z_certified.json
```

---

## Repository Layout

```text
.
├── README.md                    # Overview, Master Record Holders, figures, verification guide
├── catalog.json                 # Auto-generated exact metrics table for all 69 verified JSONs
├── docs/
│   └── PROGRESSION.md           # Research chronicle (Rounds 0–8) + structural & obstruction theorems
├── models/                      # 1:1 true-scale 3D-printable STL & OBJ meshes (zero exaggeration)
│   ├── polyhedron_220v_436f_regular_tet_r8_1to1_100mm.{stl,obj}
│   ├── cap_57v_ns8_r8_1to1_100mm.{stl,obj}
│   ├── polyhedron_flagship2_93v_364v_sub165_truescale_1to1.{stl,obj}
│   ├── cap_flagship2_93v_364v_sub165_truescale_1to1.{stl,obj}
│   ├── polyhedron_flagship1b_57v_220v_truescale169_truescale_1to1.{stl,obj}
│   ├── polyhedron_flagship1a_57v_220v_sub168_truescale_1to1.{stl,obj}
│   ├── polyhedron_97v_190f_zerodeg3_r8_1to1_100mm.{stl,obj}
│   ├── polyhedron_87v_170f_lens_r8_1to1_100mm.{stl,obj}
│   ├── polyhedron_220v_drawable_tet_truescale_1to1.{stl,obj}
│   ├── polyhedron_220v_regular_tet_truescale_1to1.{stl,obj}
│   └── cap_57v_finite_z_truescale_1to1.{stl,obj}
├── verify/
│   ├── verify_all.py                    # Standalone 100% exact-Fraction + Z3 verifier (--quick / --full)
│   ├── verify_r8_finite_z.py            # Round 8 216/265-bit mpmath.iv verifier (1/9.10 tet + 97v/87v lenses)
│   ├── certify_onering_iv.py            # Round 8 Anti-Wrapping Adaptive Edge-Crossing 200-bit iv certifier
│   ├── verify_onering_standalone.py     # Standalone verifier for Round 8 One Ring 220v/364v flagships
│   ├── certify_finite_s_v2.py           # Round 7 200-bit outward-rounded mpmath.iv finite-height certifier
│   └── verify_finite_z_standalone.py    # Round 7 standalone finite-height verifier
├── examples/
│   ├── champions/               # 37 flagship verified record holders (convex caps, closed 3D, finite-z, abstract)
│   └── history/                 # 32 verified historical stepping stones (Rounds 0–8)
└── figures/
    ├── render_figures.py        # Reproduces cap_28v_3rim_stacked and progression_pareto
    ├── progression_pareto.{png,svg}
    ├── r8_finite_z_cap_57v_truescale.{png,svg}
    ├── r8_finite_z_polyhedron_220v_tet_3d.{png,svg}
    ├── r8_lens_97v_zerodeg3_certified.{png,svg}
    ├── r8_lens_87v_certified.{png,svg}
    ├── r8_polyhedron_868v_regtet_154deg.{png,svg}
    ├── r8_cap_480v_mwf63_151deg.{png,svg}
    ├── r8_onering_flagship2_93v_sub165.{png,svg}
    ├── r8_onering_flagship1b_57v_169deg.{png,svg}
    ├── r8_onering_tet3d_and_pareto.{png,svg}
    └── ... (27 matched .png + .svg publication figure pairs in total)
```

For the full round-by-round research chronicle, historical stepping stones, and
structural minimality/obstruction theorems (Rounds 0–8, including `SNSF_{5k+4}` and
its $154.286^\circ$ floor, the $150.000^\circ$ Thales Disk + Polygon Angle-Sum Theorem,
the Maxwell Needle Escape Obstruction, the Anti-Wrapping Adaptive Edge-Crossing Lemma,
Exact Reference Unfolding $U_0$ + Zero-Winding Local Holonomy, and the `97v` exact
physical unfolding ceiling at $s = 1/1000$ vs. $1/750$), see
[`docs/PROGRESSION.md`](docs/PROGRESSION.md).
