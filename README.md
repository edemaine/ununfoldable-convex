# Verified Counterexamples to Dürer's Conjecture

A curated, machine-verified archive of strictly convex triangulated open caps and
closed 3D polyhedra that admit **no non-overlapping edge unfolding** (counterexamples
to Dürer's conjecture), together with a standalone **100% exact-rational (`Fraction`)
+ Z3** verifier and publication-grade true-scale figures.

Every example in `examples/` is stored with exact rational (or exact integer)
coordinates and verified with **zero float64 screening** by
[`verify/verify_all.py`](verify/verify_all.py). All metrics in the tables below are
auto-computed directly from the JSON files and archived in [`catalog.json`](catalog.json).

![Verified Record Progression (Rounds 0–4)](figures/progression_pareto.png)

---

## Master Record Holders

### Closed Strictly Convex 3D Polyhedra

| Record Category | File | $V$ | $E$ | $F$ | $\min\deg$ | Exact 3D Half-Spaces | $\theta_{\max}$ | Top / Bot $\log_{10}(d_{\min}/D)$ | Max $P / Z$ bits |
| :--- | :--- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| **Smallest Closed 3D Polyhedron** (4×28v tet) | [`polyhedron_104v_204f_tet.json`](examples/champions/polyhedron_104v_204f_tet.json) | **104** | 306 | **204** | 3 | 20,604 | $179.9989^\circ$ | $-37.47$ / $-47.49$ | 193 / 487 |
| **Smallest 2-Cap Lens Polyhedron** (50v+106v) | [`polyhedron_153v_302f_lens.json`](examples/champions/polyhedron_153v_302f_lens.json) | **153** | 453 | **302** | 3 | 45,300 | $179.9993^\circ$ | $-5.70$ / $-6.14$ | 81 / 267 |
| **Lowest-Angle Zero-Deg-3 Closed 3D** | [`polyhedron_220v_436f_167deg_zerodeg3.json`](examples/champions/polyhedron_220v_436f_167deg_zerodeg3.json) | 220 | 654 | 436 | **4** | 94,612 | **$167.1338^\circ$** | $-4.85$ / $-5.49$ | 17 / 183 |
| **Most Drawable Closed 3D Polyhedron** | [`polyhedron_220v_436f_drawable_tet.json`](examples/champions/polyhedron_220v_436f_drawable_tet.json) | 220 | 654 | 436 | 3 | 94,612 | $176.2256^\circ$ | **$-2.08$** / $-5.27$ | **14** / 274 |
| *Baseline: Barish (2025) 4×71v tet* | *(from [`r0_barish_71v_3rim.json`](examples/history/r0_barish_71v_3rim.json))* | *276* | *822* | *548* | *3* | — | *$180.0000^\circ$* | *$-34.82$* | *169 / 297* |

### Strictly Convex Open Caps & Abstract Benchmark

| Record Category | File | $V$ ($n_{\text{rim}}$) | $F$ | $\min d_{\text{int}}$ | Stacked? | $\theta_{\min}$ | $\theta_{\max}$ | $d_{\min}/D$ ($\log_{10}$) | $P / Z$ bits |
| :--- | :--- | ---: | ---: | ---: | :---: | ---: | ---: | ---: | ---: |
| **Smallest Strictly Convex 3-Rim Cap** | [`cap_28v_3rim_stacked.json`](examples/champions/cap_28v_3rim_stacked.json) | **28** (3) | **51** | 3 | **Yes** | $0.0000^\circ$ | $179.9942^\circ$ | $2.24\times 10^{-33}$ ($-32.65$) | 145 / 381 |
| **Lowest Max Angle (Strictly Convex, Zero Deg-3)** | [`cap_57v_3rim_165deg_zerodeg3.json`](examples/champions/cap_57v_3rim_165deg_zerodeg3.json) | 57 (3) | 109 | **4** | No | $0.0005^\circ$ | **$165.4506^\circ$** | $8.19\times 10^{-9}$ ($-8.09$) | 27 / 27 |
| **Best True-Scale Drawability (Zero-Zoom 6-Rim)** | [`cap_57v_6rim_drawable_zerozoom.json`](examples/champions/cap_57v_6rim_drawable_zerozoom.json) | 57 (6) | 106 | 3 | No | $0.9313^\circ$ | $176.1629^\circ$ | **$1/63.7$ ($-1.80$)** | 10 / 34 |
| **Best 3-Rim Drawability (Regular-Triangle Tet)** | [`cap_57v_3rim_drawable_regular_tet.json`](examples/champions/cap_57v_3rim_drawable_regular_tet.json) | 57 (3) | 109 | 3 | No | $1.6089^\circ$ | $176.1777^\circ$ | **$1/124.5$ ($-2.10$)** | 9 / 30 |
| **Smallest 3-Digit Integer Grid (3-Rim, $\le 500$)** | [`cap_57v_3rim_drawable_3digit_int.json`](examples/champions/cap_57v_3rim_drawable_3digit_int.json) | 57 (3) | 109 | 3 | No | $0.5667^\circ$ | $178.0908^\circ$ | $1/240.2$ ($-2.38$) | **1 (int)** / 27 |
| **Smallest 3-Digit Integer Grid (6-Rim, $\le 950$)** | [`cap_57v_6rim_drawable_3digit_int.json`](examples/champions/cap_57v_6rim_drawable_3digit_int.json) | 57 (6) | 106 | 3 | No | $0.0757^\circ$ | $179.8428^\circ$ | $1/77.6$ ($-1.89$) | **1 (int)** / 27 |
| **Most Drawable Zero-Deg-3 Cap** (NS8) | [`cap_57v_3rim_ns8_drawable_zerodeg3.json`](examples/champions/cap_57v_3rim_ns8_drawable_zerodeg3.json) | 57 (3) | 109 | **4** | No | $1.4084^\circ$ | $175.3320^\circ$ | $1/327.9$ ($-2.52$) | 9 / **17** |
| **Largest Minimum Angle $\theta_{\min}$** (F8) | [`cap_57v_3rim_f8_max_thetamin.json`](examples/champions/cap_57v_3rim_f8_max_thetamin.json) | 57 (3) | 109 | 3 | No | **$2.3773^\circ$** | $175.1882^\circ$ | $1/820.5$ ($-2.91$) | 9 / **17** |
| **Lowest Max Angle (Abstract, No Convex Lift)** | [`abstract_cap_63v_9rim_140deg.json`](examples/champions/abstract_cap_63v_9rim_140deg.json) | 63 (9) | 115 | **4** | No | $0.0017^\circ$ | **$140.2505^\circ$** | $1.10\times 10^{-9}$ ($-8.96$) | 20 / — |
| *Baseline: Barish (2025) 3-Rim Cap* | [`r0_barish_71v_3rim.json`](examples/history/r0_barish_71v_3rim.json) | *71 (3)* | *137* | *3* | *Yes* | *$0.0000^\circ$* | *$180.0000^\circ$* | *$1.52\times 10^{-35}$ ($-34.82$)* | *169 / 297* |

---

## Flagship Visualizations

### 1. Smallest Strictly Convex 3-Rim Cap (`28v / 51f`, Purely Stacked → `104v / 204f` in 3D)
A single bent-arm hub mechanism (`r`, pivot `l`, core helper `w_H2`, 7v pocket `H`,
macro splitter `s_l`, and 14v double-gadget `GlA`/`GlB`) proves UNSAT with just one
Mode-A hub-fan witness at `r`. Four copies assemble into the 104-vertex / 204-face
closed strictly convex 3D polyhedron.

![28-Vertex Purely Stacked 3-Rim Cap](figures/cap_28v_3rim_stacked.png)
*(Vector version: [`figures/cap_28v_3rim_stacked.svg`](figures/cap_28v_3rim_stacked.svg))*

### 2. Zero-Zoom True-Scale Drawable Champions (`57v`, 1× Scale, No Loupes Required)
Every single vertex and triangle of both 57-vertex S8 forced-cycle caps is directly
legible at 1× true scale ($d_{\min}/D = 1/63.7$ for 6-rim; $d_{\min}/D = 1/124.5$ for
3-rim) with pure `edgeScore` Mode-A Z3 UNSAT and 9–10 bit $P$ denominators:

| 6-Rim Zero-Zoom Champion ($d_{\min}/D = 1/63.7$) | 3-Rim Regular-Triangle Champion ($d_{\min}/D = 1/124.5$) |
| :---: | :---: |
| ![57v 6-Rim Zero-Zoom Cap](figures/cap_57v_6rim_drawable_zerozoom.png) | ![57v 3-Rim Regular-Tet Cap](figures/cap_57v_3rim_drawable_regular_tet.png) |
| [`SVG`](figures/cap_57v_6rim_drawable_zerozoom.svg) · [`JSON`](examples/champions/cap_57v_6rim_drawable_zerozoom.json) | [`SVG`](figures/cap_57v_3rim_drawable_regular_tet.svg) · [`JSON`](examples/champions/cap_57v_3rim_drawable_regular_tet.json) |

### 3. Lowest-Angle Strictly Convex Cap (`57v / 109f`, Zero Degree-3, $\theta_{\max} = 165.4506^\circ$)
Using 6 non-stacked NS8 gadgets ($\min d_{\text{int}} = 4$) around a forced 3-cycle
reduces the maximum triangle angle by $14.55^\circ$ below $180^\circ$ with compact
27-bit exact rational coordinates:

![57v 3-Rim 165.45 deg Zero-Deg-3 Cap](figures/cap_57v_3rim_165deg_zerodeg3.png)
*(Vector version: [`figures/cap_57v_3rim_165deg_zerodeg3.svg`](figures/cap_57v_3rim_165deg_zerodeg3.svg))*

---

## Independent Verification

[`verify/verify_all.py`](verify/verify_all.py) is completely standalone and performs
**100% exact Python `fractions.Fraction` arithmetic** (zero float64 screening).

### Quick Verification (stdlib only — ~19 seconds for all 25 JSONs)
Verifies manifold topology (Euler characteristic), strict CCW orientation, all
$F(V - 3)$ exact global strict concavity inequalities (open caps), all $F(V - 3)$
exact 3D strict half-space inequalities (closed polyhedra), exact cap-to-3D coordinate
consistency, positive exact Gaussian curvatures $\kappa_z > 0$, and reproduces
[`catalog.json`](catalog.json):

```bash
python verify/verify_all.py --quick
python verify/verify_all.py --quick --write-catalog catalog.json
```

### Full Verification (stdlib + `z3-solver` — adds Exact Fraction Z3 CEGAR UNSAT)
Additionally proves via exact-`Fraction` Z3 CEGAR that **zero** rim-rooted spanning
cut forests survive first-order overlap witnesses:

```bash
pip install z3-solver

# Verify individual champions (seconds to ~2 minutes each)
python verify/verify_all.py --full examples/champions/cap_28v_3rim_stacked.json
python verify/verify_all.py --full examples/champions/cap_57v_3rim_drawable_regular_tet.json
python verify/verify_all.py --full examples/champions/cap_57v_3rim_165deg_zerodeg3.json
python verify/verify_all.py --full examples/champions/polyhedron_104v_204f_tet.json
```

---

## Repository Layout

```text
.
├── README.md                    # Overview, Master Record Holders, figures, verification guide
├── catalog.json                 # Auto-generated exact metrics table for all 25 verified JSONs
├── docs/
│   └── PROGRESSION.md           # Research chronicle (Rounds 0–4) + minimality & obstruction findings
├── verify/
│   └── verify_all.py            # Standalone 100% exact-Fraction + Z3 verifier (--quick / --full)
├── examples/
│   ├── champions/               # 13 flagship verified record holders (caps + closed 3D polyhedra)
│   └── history/                 # 12 verified historical stepping stones (Rounds 0–3)
└── figures/
    ├── render_figures.py        # Reproduces cap_28v_3rim_stacked and progression_pareto
    ├── progression_pareto.{png,svg}
    ├── cap_28v_3rim_stacked.{png,svg}
    ├── cap_57v_6rim_drawable_zerozoom.{png,svg}
    ├── cap_57v_3rim_drawable_regular_tet.{png,svg}
    └── cap_57v_3rim_165deg_zerodeg3.{png,svg}
```

For the full round-by-round research chronicle, historical stepping stones, and
structural minimality/obstruction theorems, see [`docs/PROGRESSION.md`](docs/PROGRESSION.md).
