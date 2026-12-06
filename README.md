# More Counterexamples to Dürer's Conjecture

A curated, machine-verified archive of strictly convex triangulated open caps,
closed 3D polyhedra, and **1:1 true-scale 3D-printable / paper-craft models**
that admit **no non-overlapping edge unfolding** (counterexamples to Dürer's
conjecture), together with standalone exact-rational (`Fraction`) + Z3 and
200-to-266-bit outward-rounded interval-arithmetic (`mpmath.iv`) verifiers and
publication-grade vector figures.

This work builds directly on **Robert D. Barish's 2026 breakthrough**
([RBarish-UTokyo/Durer-Counterexample-Lean4](https://github.com/RBarish-UTokyo/Durer-Counterexample-Lean4)),
which gave the first counterexample to Dürer's conjecture (a 71-vertex shallow
cap assembled into a 276-vertex closed polyhedron, verified in Lean 4). Starting
from Barish's construction, this archive pushes counterexamples across every
major geometric axis — **vertex count**, **macroscopic 3D height and volume**,
**tactile dihedral bend angles**, **minimum edge length and face angle**,
**maximum triangle angle**, and **eliminating all degree-3 vertices**
($\min\deg = 4$). Every example in `examples/` is stored with exact rational (or
integer) coordinates and verified with **zero float64 screening**.

For the full chronological round-by-round history, historical stepping stones (`examples/history/`), and proved minimality/obstruction theorems, see [`docs/PROGRESSION.md`](docs/PROGRESSION.md). Complete auto-generated metrics for all 109 verified JSON files live in [`catalog.json`](catalog.json).

![Verified Record Progression](figures/progression_pareto.png)
*(Vector version: [`figures/progression_pareto.svg`](figures/progression_pareto.svg))*

---

## Current Best Results

### Closed Strictly Convex 3D Polyhedra

All records below (except the single `min_deg = 3` fat-angle entry and Barish's baseline) are **zero-degree-3** ($\min\deg = 4$, strictly non-stacked) and verified with exact 3D half-spaces. Entries marked **finite-Z** are rigorously certified directly at their literal 3D coordinates $Q_i \in \mathbb{Q}^3$ via 200-to-266-bit outward-rounded `mpmath.iv` + Z3 CEGAR (no $s \to 0^+$ limit needed).

| Record Category | File | $V$ | $F$ | $\min\deg$ | $\theta_{\max}^{3\text{D}}$ | Key Metric |
| :--- | :--- | ---: | ---: | ---: | ---: | :--- |
| **Smallest Closed 3D Polyhedron** (2-cap lens, finite-Z) | [`polyhedron_87v_170f_zerodeg3_r12_finite_z_certified.json`](examples/champions/polyhedron_87v_170f_zerodeg3_r12_finite_z_certified.json) | **87** | **170** | **4** | $179.99^\circ$ | $H/D = 2.51 \times 10^{-10}$ (266b `iv`, 5/5 cases) |
| **Tallest Sub-100 Closed Polyhedron** (2-cap lens, finite-Z) | [`polyhedron_97v_190f_zerodeg3_r8_finite_z_certified.json`](examples/champions/polyhedron_97v_190f_zerodeg3_r8_finite_z_certified.json) | **97** | **190** | **4** | $178.17^\circ$ | **$H/D = 1/17{,}751$** (216b `iv`, 5/5 cases) |
| **Smallest Regular Tetrahedron** ($4\times 28\text{v}$, finite-Z) | [`polyhedron_104v_204f_regtet_zerodeg3_r12_finite_z_certified.json`](examples/champions/polyhedron_104v_204f_regtet_zerodeg3_r12_finite_z_certified.json) | **104** | **204** | **4** | $179.89^\circ$ | $Z_{\max}/D = 4.90 \times 10^{-10}$ (266b `iv`) |
| **Tallest Macroscopic 3D Dome & First Sub-200v** (finite-Z, 0 fans) | [`polyhedron_196v_ns7_r12_sub200_zm2360_certified.json`](examples/champions/polyhedron_196v_ns7_r12_sub200_zm2360_certified.json) | **196** | **388** | **4** | $179.97^\circ$ | **$Z_{\max}/D = 0.2360 = 1/4.24$** (**$2.174\times$** flat-tet vol, $\Theta_{\text{cap}} = 41.0^\circ$) |
| **Smallest Macroscopic Zero-Splitter Tet** (finite-Z, 0 fans) | [`polyhedron_208v_412f_r11_54v_nosplitter_zm08_certified.json`](examples/champions/polyhedron_208v_412f_r11_54v_nosplitter_zm08_certified.json) | **208** | **412** | **4** | $179.52^\circ$ | **$Z_{\max}/D = 1/12.5$** ($1.485\times$ vol, $d/D = 1/415$) |
| **Largest Min Dihedral Bend (Most Tactile)** (finite-Z, 0 fans) | [`polyhedron_220v_436f_r11_ns8_tactile_zm09_certified.json`](examples/champions/polyhedron_220v_436f_r11_ns8_tactile_zm09_certified.json) | 220 | 436 | **4** | $175.32^\circ$ | **$\delta_{\min} = 2.80 \times 10^{-3\circ}$**, $\kappa = 10^{6.36}$, $Z/D = 1/11.1$ |
| **Lowest Finite-Z Curvature Ratio** (pure edge-only, 0 fans) | [`polyhedron_220v_436f_r11_ns8_lowkappa_zm05_certified.json`](examples/champions/polyhedron_220v_436f_r11_ns8_lowkappa_zm05_certified.json) | 220 | 436 | **4** | $176.05^\circ$ | **$\kappa = 10^{6.19}$**, $\delta_{\min} = 1.82 \times 10^{-3\circ}$, $Z/D = 1/20.0$ |
| **Most Spread-Out Macroscopic 3D** (finite-Z) | [`polyhedron_220v_436f_ns8_r9_physical_zm12_certified.json`](examples/champions/polyhedron_220v_436f_ns8_r9_physical_zm12_certified.json) | 220 | 436 | **4** | $174.56^\circ$ | **$d/D = 1/293$**, $Z/D = 1/8.33$, $\theta_{\min} = 1.06^\circ$ |
| **Largest Min Face Angle in Macroscopic 3D** (finite-Z, 0 fans) | [`polyhedron_220v_436f_f8_r9_physical_certified.json`](examples/champions/polyhedron_220v_436f_f8_r9_physical_certified.json) | 220 | 436 | 3 | $174.83^\circ$ | **$\theta_{\min} = 2.17^\circ$**, $Z/D = 1/13.5$, $d/D = 1/425$ |
| **Lowest Max Face Angle (Macroscopic Finite-Z)** | [`polyhedron_flagship2_93v_364v_sub165_certified.json`](examples/champions/polyhedron_flagship2_93v_364v_sub165_certified.json) | 364 | 724 | **4** | **$164.59^\circ$** | $Z_{\max}/D = 1/51.7$, $d/D = 1/1{,}803$ |
| **Lowest Max Face Angle Overall** ($4\times\text{SNSF-Q86}$) | [`polyhedron_2116v_4228f_regtet_snsfq86_k16d6_151deg.json`](examples/champions/polyhedron_2116v_4228f_regtet_snsfq86_k16d6_151deg.json) | 2,116 | 4,228 | **4** | **$151.85^\circ$** | Within $1.85^\circ$ of proved $150^\circ$ barrier (8.93M half-spaces) |
| *Baseline: Barish (2026)* | *(from [`r0_barish_71v_3rim.json`](examples/history/r0_barish_71v_3rim.json))* | *276* | *548* | *3* | *$180.00^\circ$* | *$d/D = 1.5 \times 10^{-35}$, $s = 2^{-32768}$* |

### Strictly Convex Open Caps

| Record Category | File | $V$ ($n_{\text{rim}}$) | $F$ | $\min d_{\text{int}}$ | $\theta_{\min}$ | $\theta_{\max}$ | $d_{\min}/D$ |
| :--- | :--- | ---: | ---: | ---: | ---: | ---: | ---: |
| **Smallest 3-Rim Cap (Zero-Deg-3)** *(proved sharp)* | [`cap_28v_3rim_zerodeg3.json`](examples/champions/cap_28v_3rim_zerodeg3.json) | **28** (3) | **51** | **4** | $0.000^\circ$ | $179.81^\circ$ | $2.8 \times 10^{-41}$ |
| **Smallest Purely Stacked 3-Rim Cap** | [`cap_28v_3rim_stacked.json`](examples/champions/cap_28v_3rim_stacked.json) | **28** (3) | **51** | 3 | $0.000^\circ$ | $179.99^\circ$ | $2.2 \times 10^{-33}$ |
| **Tallest Macroscopic Finite-Z Cap** ($Z_{\max}/D = 1/4.24$) | [`cap_51v_ns7_r12_sub200_zm2360_certified.json`](examples/champions/cap_51v_ns7_r12_sub200_zm2360_certified.json) | **51** (3) | **97** | **4** | $0.004^\circ$ | $179.97^\circ$ | $1/4{,}935$ |
| **Smallest Zero-Splitter Cap (Zero-Deg-3)** | [`cap_54v_3rim_nosplitter_ns8_spread.json`](examples/champions/cap_54v_3rim_nosplitter_ns8_spread.json) | **54** (3) | **103** | **4** | $0.264^\circ$ | $179.45^\circ$ | $1/396$ |
| **Smallest Zero-Splitter Cap (6-Rim)** | [`cap_51v_6rim_nosplitter_barish7.json`](examples/champions/cap_51v_6rim_nosplitter_barish7.json) | **51** (6) | **94** | 3 | $0.055^\circ$ | $179.42^\circ$ | $1/483$ |
| **Most Spread-Out Cap Overall** (6-rim) | [`cap_57v_6rim_s8_ultra_spread.json`](examples/champions/cap_57v_6rim_s8_ultra_spread.json) | 57 (6) | 106 | 3 | $0.957^\circ$ | $177.67^\circ$ | **$1/60.5$** |
| **Most Spread-Out Zero-Deg-3 Cap** (6-rim, integer 2D) | [`cap_57v_6rim_ns8_zerodeg3_spread.json`](examples/champions/cap_57v_6rim_ns8_zerodeg3_spread.json) | 57 (6) | 106 | **4** | $0.329^\circ$ | $179.12^\circ$ | **$1/75.4$** |
| **Most Spread-Out 3-Rim Flat-Rim Cap** | [`cap_57v_3rim_s8_equil_spread.json`](examples/champions/cap_57v_3rim_s8_equil_spread.json) | 57 (3) | 109 | 3 | $0.893^\circ$ | $177.83^\circ$ | **$1/101.1$** |
| **Largest Minimum Face Angle** (integer 2D) | [`cap_57v_3rim_f8_max_thetamin.json`](examples/champions/cap_57v_3rim_f8_max_thetamin.json) | 57 (3) | 109 | 3 | **$2.532^\circ$** | $174.76^\circ$ | $1/512$ |
| **Smallest 3-Digit Integer Grid** (3-rim $\le 500$ / 6-rim $\le 950$) | [`cap_57v_3rim_drawable_3digit_int.json`](examples/champions/cap_57v_3rim_drawable_3digit_int.json) · [`6-rim`](examples/champions/cap_57v_6rim_drawable_3digit_int.json) | 57 (3/6) | 109/106 | 3 | $0.567^\circ$ | $178.09^\circ$ | $1/240$ · $1/77.6$ |
| **Lowest Max Angle Multi-Rim Cap** *(3-rim `SNSF-Q86` reaches $151.85^\circ$)* | [`cap_480v_99rim_6xmwf63_k15d6_151deg.json`](examples/champions/cap_480v_99rim_6xmwf63_k15d6_151deg.json) | 480 (99) | 859 | **4** | $0.000^\circ$ | **$151.95^\circ$** | $6.9 \times 10^{-28}$ |
| *Baseline: Barish (2026) 3-Rim Cap* | [`r0_barish_71v_3rim.json`](examples/history/r0_barish_71v_3rim.json) | *71 (3)* | *137* | *3* | *$0.000^\circ$* | *$180.00^\circ$* | *$1.5 \times 10^{-35}$* |

### Abstract Curvature Benchmarks (Non-Lifted)

The four benchmarks below use **abstract positive curvature weights $\kappa_z > 0$** rather than curvatures induced by a concave 3D lift $Z$ (so they are not 3D polyhedral caps, though the 55v clamshell triangulation is flat-rim concave-liftable). See [`docs/PROGRESSION.md`](docs/PROGRESSION.md) for the proved geometric obstruction theorems explaining why lifted convex caps cannot cross the $150^\circ$ barrier via these local routes.

| Benchmark Category | File | $V$ ($n_{\text{rim}}$) | $F$ | $\min d_{\text{int}}$ | $\theta_{\min}$ | $\theta_{\max}$ | $d_{\min}/D$ |
| :--- | :--- | ---: | ---: | ---: | ---: | ---: | ---: |
| **Smallest & Most Spread-Out Abstract Cap** | [`abstract_cap_22v_4rim_spread_deg4.json`](examples/champions/abstract_cap_22v_4rim_spread_deg4.json) | **22** (4) | **38** | **4** | $0.032^\circ$ | $179.61^\circ$ | **$1/49.8$** |
| **Blind-Discovered Pocket-Free 3-Rim Cap** | [`abstract_cap_42v_3rim_blind_deg4.json`](examples/champions/abstract_cap_42v_3rim_blind_deg4.json) | **42** (3) | **79** | **4** | $0.778^\circ$ | $174.92^\circ$ | **$1/153$** |
| **Clamshell Open-Spiral** (concave-liftable mesh) | [`abstract_cap_55v_4rim_clamshell_spiral.json`](examples/champions/abstract_cap_55v_4rim_clamshell_spiral.json) | 55 (4) | 104 | 3 | **$1.008^\circ$** | **$169.89^\circ$** | $1/550$ |
| **Lowest Max Angle Overall (Abstract)** | [`abstract_cap_63v_9rim_140deg.json`](examples/champions/abstract_cap_63v_9rim_140deg.json) | 63 (9) | 115 | **4** | $0.002^\circ$ | **$140.25^\circ$** | $1.1 \times 10^{-9}$ |

---

## Featured 1:1 True-Scale 3D-Printable & Paper-Craft Models

Watertight STL/OBJ meshes exported directly from the certified exact rational 3D coordinates $Q_i \in \mathbb{Q}^3$ with **zero exaggeration in $x, y, z$** (scaled uniformly to a 100 mm edge), paired with raw hairline SVGs for laser-scoring. Additional models live in [`models/`](models/) (78 meshes and 12 hairline SVGs in total).

| Model | STL | OBJ | Hairline SVG | Geometry |
| :--- | :---: | :---: | :---: | :--- |
| **196v Sub-200v Super-Dome RegTet** *(tallest)* | [`STL`](models/polyhedron_196v_ns7_r12_sub200_zm2360_1to1_100mm.stl) | [`OBJ`](models/polyhedron_196v_ns7_r12_sub200_zm2360_1to1_100mm.obj) | [`Cap SVG`](models/cap_51v_ns7_r12_sub200_zm2360_100mm_raw_hairline.svg) | $V=196, F=388, \min\deg=4$, $Z_{\max}/D = 1/4.24$ ($2.174\times$ vol) |
| **220v Tactile-Dihedral RegTet** *(largest $\delta_{\min}$)* | [`STL`](models/polyhedron_220v_r11_ns8_tactile_zm09_1to1_100mm.stl) | [`OBJ`](models/polyhedron_220v_r11_ns8_tactile_zm09_1to1_100mm.obj) | [`Cap SVG`](models/cap_57v_r11_ns8_tactile_zm09_raw_hairline.svg) | $V=220, F=436, \min\deg=4$, $\delta_{\min} = 2.80\times 10^{-3\circ}$, $Z/D = 1/11.1$ |
| **220v Lowest-$\kappa$ Pure-Edge RegTet** | [`STL`](models/polyhedron_220v_r11_ns8_lowkappa_zm05_1to1_100mm.stl) | [`OBJ`](models/polyhedron_220v_r11_ns8_lowkappa_zm05_1to1_100mm.obj) | [`Cap SVG`](models/cap_57v_r11_ns8_lowkappa_zm05_raw_hairline.svg) | $V=220, F=436, \min\deg=4$, $\kappa = 10^{6.19}$, $Z/D = 1/20.0$ |
| **220v Max-Spread Physical RegTet** | [`STL`](models/polyhedron_220v_ns8_r9_physical_zm12_1to1_100mm.stl) | [`OBJ`](models/polyhedron_220v_ns8_r9_physical_zm12_1to1_100mm.obj) | [`Cap SVG`](models/cap_57v_ns8_r9_physical_zm12_raw_hairline.svg) | $V=220, F=436, \min\deg=4$, $d/D = 1/293$, $Z/D = 1/8.33$, $\theta_{\min} = 1.06^\circ$ |
| **208v Zero-Splitter RegTet** | [`STL`](models/polyhedron_208v_r11_54v_nosplitter_zm08_1to1_100mm.stl) | [`OBJ`](models/polyhedron_208v_r11_54v_nosplitter_zm08_1to1_100mm.obj) | [`Cap SVG`](models/cap_54v_r11_54v_nosplitter_zm08_raw_hairline.svg) | $V=208, F=412, \min\deg=4$, $Z/D = 1/12.5$, $d/D = 1/415$ |
| **364v Sub-165° Finite-Height RegTet** | [`STL`](models/polyhedron_flagship2_93v_364v_sub165_truescale_1to1.stl) | [`OBJ`](models/polyhedron_flagship2_93v_364v_sub165_truescale_1to1.obj) | — | $V=364, F=724, \min\deg=4$, $\theta_{\max} = 164.59^\circ$, $Z/D = 1/51.7$ |
| **104v Smallest RegTet & 87v Smallest Lens** | [`104v`](models/polyhedron_104v_204f_regtet_zerodeg3_r12_finite_z_certified_1to1_100mm.stl) · [`87v`](models/polyhedron_87v_170f_zerodeg3_r12_finite_z_certified_1to1_100mm.stl) | [`104v`](models/polyhedron_104v_204f_regtet_zerodeg3_r12_finite_z_certified_1to1_100mm.obj) · [`87v`](models/polyhedron_87v_170f_zerodeg3_r12_finite_z_certified_1to1_100mm.obj) | — | $\min\deg=4$, finite-Z certified at $4.9\times 10^{-10}$ & $2.5\times 10^{-10}$ |

---

## Selected Figures

| Tallest Macroscopic 3D: `196v` Super-Dome ($Z/D = 1/4.24$, $2.174\times$ Vol) | `51v` Zero-Deg-3 Super-Dome Cap (1:1 True Scale) |
| :---: | :---: |
| ![196v Sub-200v Super-Dome 3D](figures/r12_sub200_zm2360_polyhedron_196v_3d.png) | ![51v NS7 Super-Dome Cap True Scale](figures/r12_sub200_zm2360_cap_51v_truescale.png) |
| [`SVG`](figures/r12_sub200_zm2360_polyhedron_196v_3d.svg) · [`JSON`](examples/champions/polyhedron_196v_ns7_r12_sub200_zm2360_certified.json) | [`SVG`](figures/r12_sub200_zm2360_cap_51v_truescale.svg) · [`JSON`](examples/champions/cap_51v_ns7_r12_sub200_zm2360_certified.json) |

| Smallest Regular Tet: `104v / 204f` ($\min\deg = 4$, finite-Z) | Smallest Closed 3D Polyhedron: `87v / 170f` ($\min\deg = 4$, finite-Z) |
| :---: | :---: |
| ![104v Zero-Deg-3 Regular Tetrahedron](figures/r12_104v_regtet_zerodeg3_certified.png) | ![87v Zero-Deg-3 Closed Lens](figures/r12_87v_lens_zerodeg3_certified.png) |
| [`SVG`](figures/r12_104v_regtet_zerodeg3_certified.svg) · [`JSON`](examples/champions/polyhedron_104v_204f_regtet_zerodeg3_r12_finite_z_certified.json) | [`SVG`](figures/r12_87v_lens_zerodeg3_certified.svg) · [`JSON`](examples/champions/polyhedron_87v_170f_zerodeg3_r12_finite_z_certified.json) |

![Smallest 28v Zero-Deg-3 Cap](figures/r11_ns7_and_28v_zerodeg3_cap.png)
*(Vector version: [`figures/r11_ns7_and_28v_zerodeg3_cap.svg`](figures/r11_ns7_and_28v_zerodeg3_cap.svg) · [`JSON`](examples/champions/cap_28v_3rim_zerodeg3.json))*

![2116v Closed 3D 151.85 deg Record](figures/r9_regtet_snsfq86_2116v_151deg.png)
*(Vector version: [`figures/r9_regtet_snsfq86_2116v_151deg.svg`](figures/r9_regtet_snsfq86_2116v_151deg.svg) · [`JSON`](examples/champions/polyhedron_2116v_4228f_regtet_snsfq86_k16d6_151deg.json))*

![Ultra-Spread 1x Open Cap Gallery](figures/r7_ultra_spread_gallery_1x.png)
*(Vector version: [`figures/r7_ultra_spread_gallery_1x.svg`](figures/r7_ultra_spread_gallery_1x.svg))*

All 64 matched `.png`/`.svg` figures are stored in [`figures/`](figures/) and indexed in [`docs/PROGRESSION.md`](docs/PROGRESSION.md).

---

## Independent Verification

### 1. Quick Geometry & Convexity Audit (Python stdlib only)

Checks manifold topology, CCW orientation, exact `Fraction` global strict concavity and 3D strict half-space inequalities (including all 8.93M half-spaces of the `2,116v` record), positive Gaussian curvatures, and reproduces [`catalog.json`](catalog.json) across all 109 JSONs:

```bash
python verify/verify_all.py --quick
python verify/verify_all.py --quick --write-catalog catalog.json
```

### 2. Full Exact-`Fraction` Z3 Unfoldability Proof (stdlib + `z3-solver`)

Proves via exact rational Z3 CEGAR that zero rim-rooted spanning cut forests survive first-order overlap witnesses:

```bash
pip install z3-solver
python verify/verify_all.py --full examples/champions/cap_28v_3rim_zerodeg3.json
python verify/verify_all.py --full examples/champions/cap_57v_6rim_s8_ultra_spread.json
```

### 3. Macroscopic Finite-Height `mpmath.iv` + Z3 Certification (`mpmath` + `numpy` + `z3-solver`)

Certifies strict 3D convexity, cap congruence, global outward-rounded interval-arithmetic Z3 UNSAT directly at finite 3D coordinates $Q_i \in \mathbb{Q}^3$, and independent high-precision exact 3D unfolding cross-checks:

```bash
pip install mpmath numpy z3-solver

# Tallest sub-200v Super-Dome (196v, Z/D = 1/4.24)
python verify/verify_r12_superdome.py examples/champions/polyhedron_196v_ns7_r12_sub200_zm2360_certified.json --dps 65

# Smallest finite-Z zero-deg-3 champions (104v regular tet & 87v lens)
python verify/audit_r12_finite_z_87_104.py examples/champions/polyhedron_104v_204f_regtet_zerodeg3_r12_finite_z_certified.json
python verify/audit_r12_finite_z_87_104.py examples/champions/polyhedron_87v_170f_zerodeg3_r12_finite_z_certified.json

# Tactile-dihedral & lowest-kappa pure-edge champions (220v)
python verify/verify_r11_tactile.py examples/champions/polyhedron_220v_436f_r11_ns8_tactile_zm09_certified.json
python verify/verify_r11_tactile.py examples/champions/polyhedron_220v_436f_r11_ns8_lowkappa_zm05_certified.json

# Lowest-angle macroscopic finite-height champion (364v, 164.59 deg)
python verify/verify_onering_standalone.py examples/champions/polyhedron_flagship2_93v_364v_sub165_certified.json
```

---

## Repository Layout

```text
.
├── README.md            # Summary of current best results and verification guide
├── catalog.json         # Auto-generated exact metrics for all 109 verified JSONs
├── docs/
│   └── PROGRESSION.md   # Full round-by-round chronicle (Rounds 0–12) & proved obstruction theorems
├── examples/
│   ├── champions/       # 51 current record holders (closed 3D, open caps, abstract benchmarks)
│   └── history/         # 58 archived stepping stones from Rounds 0–12 (including Barish's 71v baseline)
├── models/              # 78 watertight 1:1 STL/OBJ meshes & 12 raw hairline SVGs
├── figures/             # 64 matched publication-grade .png / .svg figure pairs
└── verify/              # Standalone exact-Fraction + Z3 and mpmath.iv finite-height verifiers
```
