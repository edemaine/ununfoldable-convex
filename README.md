# Verified Counterexamples to Dürer's Conjecture

A curated, machine-verified archive of strictly convex triangulated open caps,
closed 3D polyhedra, and **1:1 true-scale 3D-printable models** that admit **no
non-overlapping edge unfolding** (counterexamples to Dürer's conjecture), together
with standalone **100% exact-rational (`Fraction`) + Z3** and **200-bit outward-rounded
interval-arithmetic (`mpmath.iv`) finite-height** verifiers and publication-grade figures.

Every JSON example in `examples/` is stored with exact rational (or exact integer)
coordinates and verified with **zero float64 screening** by
[`verify/verify_all.py`](verify/verify_all.py) (and for macroscopic finite-height
3D certificates, [`verify/verify_finite_z_standalone.py`](verify/verify_finite_z_standalone.py)).
All metrics in the tables below are auto-computed directly from the JSON files and
archived in [`catalog.json`](catalog.json).

![Verified Record Progression (Rounds 0–7)](figures/progression_pareto.png)

---

## Round 7 Highlights

- **Track 1 — First Rigorously Certified Macroscopic Finite-Height Counterexamples ($Z_{\max}/D = 1/18.78$) & 1:1 3D-Printable STL/OBJ Models:** Moving beyond the asymptotic shallow-cap limit ($s \to 0^+$), 200-bit outward-rounded `mpmath.iv` Z3 CEGAR certification + 60/60 independent 200-digit exact 3D triangle-by-triangle unfolding cross-checks certify macroscopic, physically printable strictly convex counterexamples at exact rational coordinates $Q_i \in \mathbb{Q}^3$:
  - **Tallest Certified Finite-Height Counterexample:** [`cap_57v_3rim_ns8_finite_z_certified.json`](examples/champions/cap_57v_3rim_ns8_finite_z_certified.json) & [`polyhedron_220v_436f_regular_tet_finite_z_certified.json`](examples/champions/polyhedron_220v_436f_regular_tet_finite_z_certified.json) — **$V = 220$, $F = 436$, $\min\deg = 4$**, exact $A_4$ symmetry, all **94,612** exact 3D half-spaces $< 0$, certified at **$Z_{\max}/D = 0.053261 = 1/18.78$** (`mpmath.iv` Z3 UNSAT in 120.7s).
  - **Drawable Finite-Height Companion:** [`cap_57v_3rim_ns8_drawable_finite_z_certified.json`](examples/champions/cap_57v_3rim_ns8_drawable_finite_z_certified.json) & [`polyhedron_220v_436f_drawable_tet_finite_z_certified.json`](examples/champions/polyhedron_220v_436f_drawable_tet_finite_z_certified.json) — **$d_{\min}/D = 1/472.7$**, **$Z_{\max}/D = 0.038500 = 1/25.97$**, $\kappa_{\max}/\kappa_{\min} = 4.02 \times 10^7$ (`mpmath.iv` Z3 UNSAT in 79.1s).
  - **Zero-Exaggeration 1:1 3D-Printable Models (`100 mm` edge, ZERO $x/y/z$ scaling distortion):** Ready-to-print `.stl` and `.obj` meshes in [`models/`](#11-true-scale-3d-printable-models-models).
- **Track 2 — Ultra-Spread Strictly Convex Champions (All Exact `Fraction` Mode-A Pure `edgeScore` UNSAT):**
  - **Overall Most Spread-Out Strictly Convex Cap:** [`cap_57v_6rim_s8_ultra_spread.json`](examples/champions/cap_57v_6rim_s8_ultra_spread.json) reaches **$d_{\min}/D = 1/60.49$** ($\log_{10} = -1.78$, **+33.04 orders of magnitude** above Barish).
  - **Widest 3-Rim Equilateral Flat-Rim Cap:** [`cap_57v_3rim_s8_equil_spread.json`](examples/champions/cap_57v_3rim_s8_equil_spread.json) reaches **$d_{\min}/D = 1/101.12$** ($\log_{10} = -2.00$).
  - **New Records Across Every 1× Drawable Sub-Category:** Highest minimum angle $\theta_{\min} = 2.5318^\circ$ ([`cap_57v_3rim_f8_max_thetamin.json`](examples/champions/cap_57v_3rim_f8_max_thetamin.json), integer $P$), widest zero-deg-3 caps at $1/75.44$ (6-rim integer $P$: [`cap_57v_6rim_ns8_zerodeg3_spread.json`](examples/champions/cap_57v_6rim_ns8_zerodeg3_spread.json)) and $1/181.37$ (3-rim flat-rim: [`cap_57v_3rim_ns8_zerodeg3_spread.json`](examples/champions/cap_57v_3rim_ns8_zerodeg3_spread.json)), low-obtuseness zero-deg-3 integer cap ($1/276.6$, $\theta \in [1.36^\circ, 173.20^\circ]$: [`cap_57v_3rim_ns8_zerodeg3_lowobtuse.json`](examples/champions/cap_57v_3rim_ns8_zerodeg3_lowobtuse.json)), joint spread+angle 6-rim integer cap ($1/258.3$, $\theta_{\min} = 2.22^\circ$: [`cap_57v_6rim_f8_joint_spread.json`](examples/champions/cap_57v_6rim_f8_joint_spread.json)), and first 100% flat-rim ($Z_{\text{rim}} = 0$) 6-rim cap ($1/181.32$: [`cap_57v_6rim_s8_flatrim.json`](examples/champions/cap_57v_6rim_s8_flatrim.json)).
- **Track 3 — Shattering the $157.500^\circ$ Single-Layer Floor ($154.060^\circ$ Cap) & First Sub-$160^\circ$ Closed 3D Polyhedron ($158.335^\circ$):**
  - **Diagonal-Flipped Multi-Layer $k$-Wall (`MWF_{4k+3}`) Breakthrough:** Flipping $d$ bottleneck diagonals per flank with **zero extra vertices** eliminates the $157.500^\circ$ single-layer floor and unlocks the full $180^\circ - 30^\circ k/(k+1) \to 150.000^\circ$ asymptote, yielding **[`cap_240v_51rim_6xmwf31_k7d2_154deg.json`](examples/champions/cap_240v_51rim_6xmwf31_k7d2_154deg.json)** ($V = 240$, 51-rim, $F = 427$, $\min d_{\text{int}} = 4$, **$\theta_{\max} = 154.0598^\circ$**, $-25.94^\circ$ below $180^\circ$) and compact sibling **[`cap_180v_39rim_6xmwf23_k5d1_155deg.json`](examples/champions/cap_180v_39rim_6xmwf23_k5d1_155deg.json)** ($V = 180$, **$\theta_{\max} = 155.2632^\circ$**).
  - **First Sub-$160^\circ$ Closed 3D Strictly Convex Polyhedron:** **[`polyhedron_484v_964f_regtet_158deg.json`](examples/champions/polyhedron_484v_964f_regtet_158deg.json)** ($V = 484$, $F = 964$, $\min\deg = 4$, **$\theta_{\max}^{3\text{D}} = 158.3351^\circ$**, 463,684 exact 3D half-spaces $< 0$, exact $T_d$-congruent $4 \times \text{NS18}$ regular tet) plus compact sibling **[`polyhedron_364v_724f_regtet_161deg.json`](examples/champions/polyhedron_364v_724f_regtet_161deg.json)** ($V = 364$, $F = 724$, **$\theta_{\max}^{3\text{D}} = 160.6011^\circ$**, 261,364 exact 3D half-spaces).

---

## Earlier Milestones (Rounds 4–6)

- **Round 6:** Zero-splitter strictly convex pure-`edgeScore` caps ([`cap_54v_3rim_nosplitter_ns8_spread.json`](examples/champions/cap_54v_3rim_nosplitter_ns8_spread.json) at $54\text{v}, \min d_{\text{int}} = 4, d_{\min}/D = 1/396.0$ and [`cap_51v_6rim_nosplitter_barish7.json`](examples/champions/cap_51v_6rim_nosplitter_barish7.json) at $51\text{v}$); $6.0\times$-tighter `31v` zero-deg-3 cap polish ($\kappa_{\max}/\kappa_{\min} = 3.96 \times 10^7$, $\theta_{\max} = 168.02^\circ$); non-Barish abstract benchmarks (`42v` blind zero-deg-3, `22v` $1/49.8$ spread, `55v` Clamshell Open-Spiral); and four structural obstruction theorems.
- **Round 5:** Sub-100-vertex closed 3D polyhedra ([`polyhedron_87v_170f_lens.json`](examples/champions/polyhedron_87v_170f_lens.json) at **87v / 170f**, $-68.5\%$ vs. Barish, and [`polyhedron_97v_190f_one_ring_zerodeg3.json`](examples/champions/polyhedron_97v_190f_one_ring_zerodeg3.json) at **97v / 190f**, $\min\deg = 4$); two-point "One Ring" zero-deg-3 Pareto frontier (`31v/97v` compact vs. `57v` 1× true-scale `< 170°`); and plain 3-rim `158.33°` cap ([`cap_123v_3rim_158deg_zerodeg3.json`](examples/champions/cap_123v_3rim_158deg_zerodeg3.json)).
- **Round 4:** Smallest strictly convex 3-rim cap ([`cap_28v_3rim_stacked.json`](examples/champions/cap_28v_3rim_stacked.json), **28v / 51f**, purely stacked) and 3-digit pure-integer 2D grid champions ($\le 500$ for 3-rim, $\le 950$ for 6-rim).

---

## Master Record Holders

### Closed Strictly Convex 3D Polyhedra

| Record Category | File | $V$ | $E$ | $F$ | $\min\deg$ | Exact 3D Half-Spaces | $\theta_{\max}^{3\text{D}}$ | Height / Spread | Max $P / Z$ bits |
| :--- | :--- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| **Smallest Closed 3D Polyhedron** (28v+62v lens) | [`polyhedron_87v_170f_lens.json`](examples/champions/polyhedron_87v_170f_lens.json) | **87** | 255 | **170** | 3 | 14,280 | $179.9974^\circ$ | $\log_{10}(d/D) = -34.05$ | 149 / 398 |
| **Smallest Zero-Deg-3 Closed 3D** (31v+69v One Ring) | [`polyhedron_97v_190f_one_ring_zerodeg3.json`](examples/champions/polyhedron_97v_190f_one_ring_zerodeg3.json) | **97** | 285 | **190** | **4** | 17,860 | $178.1699^\circ$ | $\log_{10}(d/D) = -13.24$ | 53 / 160 |
| **Tallest Finite-Height Certified 3D** (R7, 200-bit `iv`, 1:1 STL) | [`polyhedron_220v_436f_regular_tet_finite_z_certified.json`](examples/champions/polyhedron_220v_436f_regular_tet_finite_z_certified.json) | 220 | 654 | 436 | **4** | 94,612 | $173.7269^\circ$ | **$Z_{\max}/D = 1/18.78$**, $d/D = 1/748$ | 31 / 33 |
| **Drawable Finite-Height Certified 3D** (R7, 200-bit `iv`, 1:1 STL) | [`polyhedron_220v_436f_drawable_tet_finite_z_certified.json`](examples/champions/polyhedron_220v_436f_drawable_tet_finite_z_certified.json) | 220 | 654 | 436 | **4** | 94,612 | $173.7526^\circ$ | **$Z_{\max}/D = 1/25.97$**, **$d/D = 1/473$** | 31 / 33 |
| **Lowest-Angle Closed 3D Polyhedron** (R7, $4\times\text{NS18}$ RegTet) | [`polyhedron_484v_964f_regtet_158deg.json`](examples/champions/polyhedron_484v_964f_regtet_158deg.json) | 484 | 1,446 | 964 | **4** | **463,684** | **$158.3351^\circ$** | $\log_{10}(d/D) = -7.84$ | 52 / 44 |
| **Compact Low-Angle Closed 3D** (R7, $4\times\text{NS13}$ RegTet) | [`polyhedron_364v_724f_regtet_161deg.json`](examples/champions/polyhedron_364v_724f_regtet_161deg.json) | 364 | 1,086 | 724 | **4** | 261,364 | **$160.6011^\circ$** | $\log_{10}(d/D) = -8.54$ | 52 / 44 |
| **Highest 2D-Spread Shallow Tet** (4×57v tet) | [`polyhedron_220v_436f_drawable_tet.json`](examples/champions/polyhedron_220v_436f_drawable_tet.json) | 220 | 654 | 436 | 3 | 94,612 | $176.2256^\circ$ | top $d/D = 1/120.5$ ($-2.08$) | **14** / 274 |
| *Baseline: Barish (2026) 4×71v tet* | *(from [`r0_barish_71v_3rim.json`](examples/history/r0_barish_71v_3rim.json))* | *276* | *822* | *548* | *3* | — | *$180.0000^\circ$* | *$\log_{10}(d/D) = -34.82$* | *169 / 297* |

### 1:1 True-Scale 3D-Printable Models (`models/`)

All meshes below are exported directly from the rigorously certified exact rational 3D coordinates $Q_i \in \mathbb{Q}^3$ with **zero exaggeration in $x, y, z$** (scaled uniformly to a 100 mm tetrahedron edge):

| Model | STL | OBJ | Certified Source JSON | Geometry |
| :--- | :---: | :---: | :--- | :--- |
| **57v Finite-Height Open Cap (1:1)** | [`cap_57v_finite_z_truescale_1to1.stl`](models/cap_57v_finite_z_truescale_1to1.stl) | [`cap_57v_finite_z_truescale_1to1.obj`](models/cap_57v_finite_z_truescale_1to1.obj) | [`cap_57v_3rim_ns8_finite_z_certified.json`](examples/champions/cap_57v_3rim_ns8_finite_z_certified.json) | $V=57, F=109, \min d_{\text{int}}=4$, $Z_{\max}/D = 1/18.78$ |
| **220v Regular-Tet Closed Polyhedron (1:1)** | [`polyhedron_220v_regular_tet_truescale_1to1.stl`](models/polyhedron_220v_regular_tet_truescale_1to1.stl) | [`polyhedron_220v_regular_tet_truescale_1to1.obj`](models/polyhedron_220v_regular_tet_truescale_1to1.obj) | [`polyhedron_220v_436f_regular_tet_finite_z_certified.json`](examples/champions/polyhedron_220v_436f_regular_tet_finite_z_certified.json) | $V=220, F=436, \min\deg=4$, $Z_{\max}/D = 1/18.78$ |
| **220v Drawable-Tet Closed Polyhedron (1:1)** | [`polyhedron_220v_drawable_tet_truescale_1to1.stl`](models/polyhedron_220v_drawable_tet_truescale_1to1.stl) | [`polyhedron_220v_drawable_tet_truescale_1to1.obj`](models/polyhedron_220v_drawable_tet_truescale_1to1.obj) | [`polyhedron_220v_436f_drawable_tet_finite_z_certified.json`](examples/champions/polyhedron_220v_436f_drawable_tet_finite_z_certified.json) | $V=220, F=436, \min\deg=4$, $Z_{\max}/D = 1/25.97$, $d_{\min}/D = 1/472.7$ |

### Strictly Convex Open Caps

| Record Category | File | $V$ ($n_{\text{rim}}$) | $F$ | $\min d_{\text{int}}$ | Stacked? | $\theta_{\min}$ | $\theta_{\max}$ | $d_{\min}/D$ ($\log_{10}$) | $P / Z$ bits |
| :--- | :--- | ---: | ---: | ---: | :---: | ---: | ---: | ---: | ---: |
| **Smallest Strictly Convex 3-Rim Cap** | [`cap_28v_3rim_stacked.json`](examples/champions/cap_28v_3rim_stacked.json) | **28** (3) | **51** | 3 | **Yes** | $0.0000^\circ$ | $179.9942^\circ$ | $2.24\times 10^{-33}$ ($-32.65$) | 145 / 381 |
| **Smallest Zero-Deg-3 3-Rim Cap** (R6 Polish, $\kappa_r=3.96\times 10^7$) | [`cap_31v_3rim_one_ring_zerodeg3.json`](examples/champions/cap_31v_3rim_one_ring_zerodeg3.json) | **31** (3) | **57** | **4** | No | $0.0000^\circ$ | $168.0213^\circ$ | $4.48\times 10^{-13}$ ($-12.35$) | 47 / 47 |
| **Smallest Zero-Splitter 6-Rim Cap** (Barish7, pure `edgeScore`) | [`cap_51v_6rim_nosplitter_barish7.json`](examples/champions/cap_51v_6rim_nosplitter_barish7.json) | **51** (6) | **94** | 3 | No | $0.0549^\circ$ | $179.4237^\circ$ | $1/483.1$ ($-2.68$) | 11 / 30 |
| **Smallest Zero-Splitter Zero-Deg-3 Cap** (3-Rim NS8) | [`cap_54v_3rim_nosplitter_ns8_spread.json`](examples/champions/cap_54v_3rim_nosplitter_ns8_spread.json) | **54** (3) | **103** | **4** | No | $0.2640^\circ$ | $179.4493^\circ$ | $1/396.0$ ($-2.60$) | **10 / 24** |
| **Tallest Finite-Height Certified Cap** (R7, $Z_{\max}/D = 1/18.78$) | [`cap_57v_3rim_ns8_finite_z_certified.json`](examples/champions/cap_57v_3rim_ns8_finite_z_certified.json) | 57 (3) | 109 | **4** | No | $0.5272^\circ$ | $173.7269^\circ$ | $1/748.0$ ($-2.87$) | 23 / 31 |
| **Drawable Finite-Height Certified Cap** (R7, $Z_{\max}/D = 1/25.97$) | [`cap_57v_3rim_ns8_drawable_finite_z_certified.json`](examples/champions/cap_57v_3rim_ns8_drawable_finite_z_certified.json) | 57 (3) | 109 | **4** | No | $0.5938^\circ$ | $173.7526^\circ$ | **$1/472.7$ ($-2.67$)** | 21 / 31 |
| **Lowest Max Angle Overall** (R7, 51-Rim, $6\times\text{MWF31}$, $k=7, d=2$) | [`cap_240v_51rim_6xmwf31_k7d2_154deg.json`](examples/champions/cap_240v_51rim_6xmwf31_k7d2_154deg.json) | 240 (51) | 427 | **4** | No | $0.0000^\circ$ | **$154.0598^\circ$** | $5.81\times 10^{-11}$ ($-10.24$) | 47 / 37 |
| **Compact Sub-156° MWF Cap** (R7, 39-Rim, $6\times\text{MWF23}$, $k=5, d=1$) | [`cap_180v_39rim_6xmwf23_k5d1_155deg.json`](examples/champions/cap_180v_39rim_6xmwf23_k5d1_155deg.json) | 180 (39) | 319 | **4** | No | $0.0000^\circ$ | **$155.2632^\circ$** | $1.19\times 10^{-9}$ ($-8.92$) | 37 / 30 |
| **Lowest Max Angle Plain 3-Rim** ($6\times\text{NS18}$, $k=3$) | [`cap_123v_3rim_158deg_zerodeg3.json`](examples/champions/cap_123v_3rim_158deg_zerodeg3.json) | 123 (3) | 241 | **4** | No | $0.0055^\circ$ | **$158.3342^\circ$** | $1.03\times 10^{-8}$ ($-7.99$) | 34 / 44 |
| **Compact Sub-162° Plain 3-Rim** ($6\times\text{NS13}$, $k=2$) | [`cap_93v_3rim_161deg_zerodeg3.json`](examples/champions/cap_93v_3rim_161deg_zerodeg3.json) | 93 (3) | 181 | **4** | No | $0.0251^\circ$ | $161.1727^\circ$ | $1.14\times 10^{-6}$ ($-5.94$) | 27 / 37 |
| **1× True-Scale Sub-170° Zero-Deg-3** (One Ring Drawable) | [`cap_57v_3rim_one_ring_truescale_170deg.json`](examples/champions/cap_57v_3rim_one_ring_truescale_170deg.json) | 57 (3) | 109 | **4** | No | $0.4897^\circ$ | **$169.9793^\circ$** | $1/595.0$ ($-2.77$) | **11 / 14** |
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

> **Note:** The caps below use **abstract positive curvature weights $\kappa_z > 0$** rather than curvatures induced by a concave height lift $Z$ (they are *not* strictly convex 3D polyhedral caps, though the 55v Clamshell Open-Spiral triangulation is independently verified to be flat-rim strictly concave-liftable). They serve as sharp geometric and combinatorial lower bounds.

| Benchmark Category | File | $V$ ($n_{\text{rim}}$) | $F$ | $\min d_{\text{int}}$ | Z3 Mode | $\theta_{\min}$ | $\theta_{\max}$ | $d_{\min}/D$ ($\log_{10}$) | $P$ bits |
| :--- | :--- | ---: | ---: | ---: | :---: | ---: | ---: | ---: | ---: |
| **Widest True-Scale `22v` Zero-Deg-3 Cap** (7.5× wider than R2) | [`abstract_cap_22v_4rim_spread_deg4.json`](examples/champions/abstract_cap_22v_4rim_spread_deg4.json) | **22** (4) | **38** | **4** | Mode B | $0.0317^\circ$ | $179.6091^\circ$ | **$1/49.8$ ($-1.70$)** | 14 |
| **100% Blind-Discovered Zero-Deg-3 3-Rim Cap** (Zero Barish Pockets) | [`abstract_cap_42v_3rim_blind_deg4.json`](examples/champions/abstract_cap_42v_3rim_blind_deg4.json) | **42** (3) | **79** | **4** | Mode B | $0.7777^\circ$ | $174.9207^\circ$ | **$1/153.3$ ($-2.19$)** | 14 |
| **Pocket-Free Clamshell Open-Spiral** (Flat-Rim Concave-Liftable Triangulation, Abstract Peak Weights) | [`abstract_cap_55v_4rim_clamshell_spiral.json`](examples/champions/abstract_cap_55v_4rim_clamshell_spiral.json) | 55 (4) | 104 | 3 | Mode B | **$1.0081^\circ$** | **$169.8937^\circ$** | $1/549.8$ ($-2.74$) | 14 |
| **Lowest Max Angle Overall (Abstract)** | [`abstract_cap_63v_9rim_140deg.json`](examples/champions/abstract_cap_63v_9rim_140deg.json) | 63 (9) | 115 | **4** | Mode A | $0.0017^\circ$ | **$140.2505^\circ$** | $1.10\times 10^{-9}$ ($-8.96$) | 20 |

---

## Flagship Visualizations

### 1. Round 7 Rigorously Certified Macroscopic Finite-Height Counterexample ($Z_{\max}/D = 1/18.78$, 1:1 True Scale)
Both the 57-vertex equilateral cap and the 220-vertex / 436-face regular-tetrahedron polyhedron ($\min\deg = 4$, exact $A_4$ symmetry) are certified ununfoldable at macroscopic 3D height ($Z_{\max}/D = 0.05326 = 1/18.78$, visible to the naked eye with zero vertical exaggeration!) and exported as 1:1 3D-printable `.stl` / `.obj` meshes in [`models/`](#11-true-scale-3d-printable-models-models):

| 57v Finite-Height Certified Cap ($Z_{\max}/D = 1/18.78$, 1:1 Scale) | 220v / 436f Regular-Tet Polyhedron ($Z_{\max}/D = 1/18.78$, 1:1 Scale) |
| :---: | :---: |
| ![57v Finite-Height Certified Cap](figures/finite_z_cap_57v_truescale.png) | ![220v Finite-Height Certified Tet Polyhedron](figures/finite_z_polyhedron_220v_tet_truescale.png) |
| [`SVG`](figures/finite_z_cap_57v_truescale.svg) · [`JSON`](examples/champions/cap_57v_3rim_ns8_finite_z_certified.json) · [`STL`](models/cap_57v_finite_z_truescale_1to1.stl) | [`SVG`](figures/finite_z_polyhedron_220v_tet_truescale.svg) · [`JSON`](examples/champions/polyhedron_220v_436f_regular_tet_finite_z_certified.json) · [`STL`](models/polyhedron_220v_regular_tet_truescale_1to1.stl) |

### 2. Round 7 Sub-157.5° Cap ($154.060^\circ$) & First Sub-160° Closed 3D Polyhedron ($158.335^\circ$)
Diagonal-flipped multi-layer $k$-wall gadgets (`MWF31`, $k=7, d=2$, zero extra vertices) shatter Round 5's $157.500^\circ$ single-layer floor down to **$154.0598^\circ$**, while assembling four exact $T_d$-congruent equilateral `NS18` caps onto a regular tetrahedron yields the first closed 3D strictly convex counterexample below $160^\circ$ (**$158.3351^\circ$**, 463,684 exact half-spaces):

| 51-Rim Record Cap: $154.0598^\circ$ (`240v / 427f`, $6\times\text{MWF31}$) | Closed 3D Record: $158.3351^\circ$ (`484v / 964f`, $4\times\text{NS18}$ RegTet) |
| :---: | :---: |
| ![240v 51-Rim 154.06 deg Cap](figures/cap_240v_51rim_154deg_2panel.png) | ![484v Closed 3D 158.34 deg Polyhedron](figures/polyhedron_484v_regtet_158deg_2panel.png) |
| [`SVG`](figures/cap_240v_51rim_154deg_2panel.svg) · [`JSON`](examples/champions/cap_240v_51rim_6xmwf31_k7d2_154deg.json) | [`SVG`](figures/polyhedron_484v_regtet_158deg_2panel.svg) · [`JSON`](examples/champions/polyhedron_484v_964f_regtet_158deg.json) |

### 3. Round 7 Ultra-Spread 1× True-Scale Champions Gallery ($d_{\min}/D$ up to $1/60.49$, $\theta_{\min}$ up to $2.53^\circ$)
All nine Round 7 true-scale strictly convex champions ($\kappa = \kappa(Z)$, exact `Fraction` Mode-A pure `edgeScore` Z3 UNSAT) rendered at 1× scale with zero zoom insets:

![Round 7 Ultra-Spread 1x Champions Gallery](figures/r7_ultra_spread_gallery_1x.png)
*(Vector version: [`figures/r7_ultra_spread_gallery_1x.svg`](figures/r7_ultra_spread_gallery_1x.svg))*

### 4. Round 6 Zero-Splitter Strictly Convex Cap (`54v / 103f`, Zero-Deg-3) & Non-Barish Abstract Benchmarks

| Strictly Convex: Zero-Splitter `54v` NS8 ($d_{\min}/D = 1/396$) | Abstract (Blind): `42v` 3-Rim Zero-Deg-3 ($d_{\min}/D = 1/153$) |
| :---: | :---: |
| ![54v Zero-Splitter Zero-Deg-3 NS8 Cap](figures/cap_54v_3rim_nosplitter_ns8_spread.png) | ![42v Blind-Discovered Zero-Deg-3 3-Rim Cap](figures/abstract_cap_42v_3rim_blind_deg4.png) |
| [`SVG`](figures/cap_54v_3rim_nosplitter_ns8_spread.svg) · [`JSON`](examples/champions/cap_54v_3rim_nosplitter_ns8_spread.json) | [`SVG`](figures/abstract_cap_42v_3rim_blind_deg4.svg) · [`JSON`](examples/champions/abstract_cap_42v_3rim_blind_deg4.json) |

| Abstract (Spread): `22v` 4-Rim Zero-Deg-3 ($d_{\min}/D = 1/49.8$) | Abstract (Open-Spiral): `55v` 3-Clamshell ($\theta_{\max} = 169.89^\circ$) |
| :---: | :---: |
| ![22v 4-Rim Spread Champion](figures/abstract_cap_22v_4rim_spread_deg4.png) | ![55v 3-Clamshell Open-Spiral Cap](figures/abstract_cap_55v_4rim_clamshell_spiral.png) |
| [`SVG`](figures/abstract_cap_22v_4rim_spread_deg4.svg) · [`JSON`](examples/champions/abstract_cap_22v_4rim_spread_deg4.json) | [`SVG`](figures/abstract_cap_55v_4rim_clamshell_spiral.svg) · [`JSON`](examples/champions/abstract_cap_55v_4rim_clamshell_spiral.json) |

### 5. Plain 3-Rim Angle Record (`158.33°`), "One Ring" Zero-Deg-3 Frontier (`31v/97v` vs. `57v`), & Smallest Cap (`28v → 87v`)

| Plain 3-Rim Record: $158.3342^\circ$ (`123v / 241f`, $6\times\text{NS18}$) | 1× True-Scale Sub-170° Zero-Deg-3 (`57v / 109f`, 11b/14b) |
| :---: | :---: |
| ![123v 3-Rim 158.33 deg Cap](figures/cap_123v_3rim_158deg_zerodeg3.png) | ![57v 1x True-Scale Sub-170 deg Zero-Deg-3 Cap](figures/cap_57v_3rim_one_ring_truescale_170deg.png) |
| [`SVG`](figures/cap_123v_3rim_158deg_zerodeg3.svg) · [`JSON`](examples/champions/cap_123v_3rim_158deg_zerodeg3.json) | [`SVG`](figures/cap_57v_3rim_one_ring_truescale_170deg.svg) · [`JSON`](examples/champions/cap_57v_3rim_one_ring_truescale_170deg.json) |

![One Ring 4-Objective Pareto Frontier](figures/one_ring_pareto.png)
*(Vector version: [`figures/one_ring_pareto.svg`](figures/one_ring_pareto.svg))*

![28-Vertex Purely Stacked 3-Rim Cap](figures/cap_28v_3rim_stacked.png)
*(Vector version: [`figures/cap_28v_3rim_stacked.svg`](figures/cap_28v_3rim_stacked.svg) · [`JSON`](examples/champions/cap_28v_3rim_stacked.json) · 3D Lens [`JSON`](examples/champions/polyhedron_87v_170f_lens.json))*

---

## Independent Verification

[`verify/verify_all.py`](verify/verify_all.py) is completely standalone and performs
**100% exact Python `fractions.Fraction` / arbitrary-precision LCM integer arithmetic**
(zero float64 screening). For macroscopic finite-height 3D proofs,
[`verify/verify_finite_z_standalone.py`](verify/verify_finite_z_standalone.py) and
[`verify/certify_finite_s_v2.py`](verify/certify_finite_s_v2.py) perform 200-bit
outward-rounded `mpmath.iv` Z3 CEGAR certification plus 200-digit exact 3D unfolding
cross-checks.

### Quick Verification (stdlib only — ~72 seconds for all 54 JSONs)
Verifies manifold topology (Euler characteristic), strict CCW orientation, all
$F(V - 3)$ exact global strict concavity inequalities (open caps and geometric lifts),
all $F(V - 3)$ exact 3D strict half-space inequalities (including all 463,684 half-spaces
of the 484v polyhedron and exact 4-cap $T_d$ congruence), positive exact Gaussian
curvatures $\kappa_z > 0$, and reproduces [`catalog.json`](catalog.json):

```bash
python verify/verify_all.py --quick
python verify/verify_all.py --quick --write-catalog catalog.json
```

### Full Exact-Fraction Z3 Verification (stdlib + `z3-solver`)
Additionally proves via exact-`Fraction` Z3 CEGAR that **zero** rim-rooted spanning
cut forests survive first-order overlap witnesses:

```bash
pip install z3-solver

# Verify flagship Round 4-7 champions
python verify/verify_all.py --full examples/champions/cap_57v_6rim_s8_ultra_spread.json
python verify/verify_all.py --full examples/champions/cap_57v_3rim_s8_equil_spread.json
python verify/verify_all.py --full examples/champions/cap_57v_3rim_f8_max_thetamin.json
python verify/verify_all.py --full examples/champions/cap_180v_39rim_6xmwf23_k5d1_155deg.json
python verify/verify_all.py --full examples/champions/cap_54v_3rim_nosplitter_ns8_spread.json
python verify/verify_all.py --full examples/champions/polyhedron_87v_170f_lens.json
python verify/verify_all.py --full examples/champions/polyhedron_97v_190f_one_ring_zerodeg3.json
```

### Macroscopic Finite-Height 200-Bit `mpmath.iv` Verification (`mpmath` + `numpy` + `z3-solver`)
Verifies exact 3D half-spaces, exact 4-cap congruence, global 200-bit outward-rounded
`mpmath.iv` Z3 CEGAR UNSAT at finite 3D coordinates $Q_i \in \mathbb{Q}^3$, and 60/60
independent 200-digit exact 3D triangle-by-triangle unfolding overlaps (~80–125s full;
add `--skip-z3` for ~1s geometry + 200-bit interval setup check):

```bash
pip install mpmath numpy z3-solver

python verify/verify_finite_z_standalone.py examples/champions/polyhedron_220v_436f_regular_tet_finite_z_certified.json
python verify/verify_finite_z_standalone.py examples/champions/cap_57v_3rim_ns8_drawable_finite_z_certified.json
```

---

## Repository Layout

```text
.
├── README.md                    # Overview, Master Record Holders, figures, verification guide
├── catalog.json                 # Auto-generated exact metrics table for all 54 verified JSONs
├── docs/
│   └── PROGRESSION.md           # Research chronicle (Rounds 0–7) + structural & obstruction theorems
├── models/                      # 1:1 true-scale 3D-printable STL & OBJ meshes (100 mm edge, zero exaggeration)
│   ├── cap_57v_finite_z_truescale_1to1.{stl,obj}
│   ├── polyhedron_220v_regular_tet_truescale_1to1.{stl,obj}
│   └── polyhedron_220v_drawable_tet_truescale_1to1.{stl,obj}
├── verify/
│   ├── verify_all.py            # Standalone 100% exact-Fraction + Z3 verifier (--quick / --full)
│   ├── certify_finite_s_v2.py   # 200-bit outward-rounded mpmath.iv finite-height 3D overlap certifier
│   └── verify_finite_z_standalone.py  # Standalone finite-height verifier & 200-digit 3D cross-checker
├── examples/
│   ├── champions/               # 32 flagship verified record holders (convex caps, closed 3D, finite-z, abstract)
│   └── history/                 # 22 verified historical stepping stones (Rounds 0–5)
└── figures/
    ├── render_figures.py        # Reproduces cap_28v_3rim_stacked and progression_pareto
    ├── progression_pareto.{png,svg}
    ├── finite_z_cap_57v_truescale.{png,svg}
    ├── finite_z_polyhedron_220v_tet_truescale.{png,svg}
    ├── cap_240v_51rim_154deg_2panel.{png,svg}
    ├── polyhedron_484v_regtet_158deg_2panel.{png,svg}
    ├── r7_ultra_spread_gallery_1x.{png,svg}
    ├── one_ring_pareto.{png,svg}
    ├── cap_54v_3rim_nosplitter_ns8_spread.{png,svg}
    ├── abstract_cap_42v_3rim_blind_deg4.{png,svg}
    ├── abstract_cap_22v_4rim_spread_deg4.{png,svg}
    ├── abstract_cap_55v_4rim_clamshell_spiral.{png,svg}
    ├── cap_57v_3rim_one_ring_truescale_170deg.{png,svg}
    ├── cap_120v_27rim_157deg_zerodeg3.{png,svg}
    ├── cap_123v_3rim_158deg_zerodeg3.{png,svg}
    ├── cap_28v_3rim_stacked.{png,svg}
    ├── cap_57v_6rim_drawable_zerozoom.{png,svg}
    ├── cap_57v_3rim_drawable_regular_tet.{png,svg}
    └── cap_57v_3rim_165deg_zerodeg3.{png,svg}
```

For the full round-by-round research chronicle, historical stepping stones, and
structural minimality/obstruction theorems (Rounds 0–7, including the Bent-Arm
$\rho$-Wall Theorem, Multi-Wall `NS_{5k+3}`/`MW_{4k+3}` and Diagonal-Flipped
`MWF_{4k+3}` $150.000^\circ$ families, Finite-Height 200-bit Certification, Open-Spiral
Maxwell–Cremona obstructions, blind $k=4, 5, 6, 7$ thresholds & dihedral-coupling
obstruction, and Mode-B Straight-Spoke Lemma), see [`docs/PROGRESSION.md`](docs/PROGRESSION.md).
