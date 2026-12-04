# Verified Counterexamples to Dürer's Conjecture

A curated, machine-verified archive of strictly convex triangulated open caps and
closed 3D polyhedra that admit **no non-overlapping edge unfolding** (counterexamples
to Dürer's conjecture), together with a standalone **100% exact-rational (`Fraction`)
+ Z3** verifier and publication-grade true-scale figures.

Every example in `examples/` is stored with exact rational (or exact integer)
coordinates and verified with **zero float64 screening** by
[`verify/verify_all.py`](verify/verify_all.py). All metrics in the tables below are
auto-computed directly from the JSON files and archived in [`catalog.json`](catalog.json).

![Verified Record Progression (Rounds 0–5)](figures/progression_pareto.png)

---

## Round 5 Highlights

- **Sub-100-Vertex Closed 3D Polyhedra:** Asymmetric 2-cap lens assemblies shatter the
  100-vertex barrier in 3D — down to **`87v / 170f`** (`28v + 62v`, **$-68.5\%$ vs.
  Barish (2026)**, 14,280 exact 3D half-spaces $< 0$) and **`97v / 190f`** with
  **zero degree-3 vertices everywhere** (`31v + 69v`, $\min\deg = 4$, 17,860 exact 3D
  half-spaces $< 0$).
- **Two-Point "One Ring" Pareto Frontier (Zero Degree-3):** Because the *Bent-Arm
  $\rho$-Wall* forces a sharp trade-off between single-hub compactness and true-scale
  macroscopic separation, the 4-objective Pareto frontier splits cleanly into two
  complementary zero-deg-3 ($\min d_{\text{int}} = 4$) champions:
  1. **Compact Corner (`31v` cap / `97v` 3D):** [`cap_31v_3rim_one_ring_zerodeg3.json`](examples/champions/cap_31v_3rim_one_ring_zerodeg3.json)
     ($31\text{v} / 57\text{f}$, $\theta_{\max} = 168.16^\circ$, single Mode-A hub-fan witness)
     $\to$ [`polyhedron_97v_190f_one_ring_zerodeg3.json`](examples/champions/polyhedron_97v_190f_one_ring_zerodeg3.json).
  2. **1× True-Scale Corner (`57v` cap):** [`cap_57v_3rim_one_ring_truescale_170deg.json`](examples/champions/cap_57v_3rim_one_ring_truescale_170deg.json)
     ($57\text{v} / 109\text{f}$, regular-triangle rim, $\theta_{\max} = 169.98^\circ < 170^\circ$,
     $d_{\min}/D = 1/595.0$, **11-bit $P$ / 14-bit $Z$**, pure `edgeScore` Mode-A UNSAT with
     zero vertex-fan witnesses).
- **Sub-160° Strictly Convex Angle Breakthrough:** Multi-wall `NS_{5k+3}` and `MW_{4k+3}`
  force-child families break the single-collector NS8 $165.000^\circ$ floor by over $7^\circ$,
  achieving **`157.7628°`** on a 27-rim cap (`120v / 211f`, within **$0.26^\circ$** of the
  proven $157.500^\circ$ single-layer $k$-wall lower bound) and **`158.3342°`** on a plain
  3-rim cap (`123v / 241f`), both with $\min d_{\text{int}} = 4$ and pure `edgeScore` UNSAT.

---

## Master Record Holders

### Closed Strictly Convex 3D Polyhedra

| Record Category | File | $V$ | $E$ | $F$ | $\min\deg$ | Exact 3D Half-Spaces | $\theta_{\max}$ | Top / Bot $\log_{10}(d_{\min}/D)$ | Max $P / Z$ bits |
| :--- | :--- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| **Smallest Closed 3D Polyhedron** (28v+62v lens) | [`polyhedron_87v_170f_lens.json`](examples/champions/polyhedron_87v_170f_lens.json) | **87** | 255 | **170** | 3 | 14,280 | $179.9974^\circ$ | $-34.05$ / $-34.80$ | 149 / 398 |
| **Smallest Zero-Deg-3 Closed 3D** (31v+69v One Ring) | [`polyhedron_97v_190f_one_ring_zerodeg3.json`](examples/champions/polyhedron_97v_190f_one_ring_zerodeg3.json) | **97** | 285 | **190** | **4** | 17,860 | $178.1699^\circ$ | $-13.24$ / $-13.13$ | 53 / 160 |
| **Lowest-Angle Zero-Deg-3 Closed 3D** (4×57v tet) | [`polyhedron_220v_436f_167deg_zerodeg3.json`](examples/champions/polyhedron_220v_436f_167deg_zerodeg3.json) | 220 | 654 | 436 | **4** | 94,612 | **$167.1338^\circ$** | $-4.85$ / $-5.49$ | 17 / 183 |
| **Most Drawable Closed 3D Polyhedron** (4×57v tet) | [`polyhedron_220v_436f_drawable_tet.json`](examples/champions/polyhedron_220v_436f_drawable_tet.json) | 220 | 654 | 436 | 3 | 94,612 | $176.2256^\circ$ | **$-2.08$** / $-5.27$ | **14** / 274 |
| *Baseline: Barish (2026) 4×71v tet* | *(from [`r0_barish_71v_3rim.json`](examples/history/r0_barish_71v_3rim.json))* | *276* | *822* | *548* | *3* | — | *$180.0000^\circ$* | *$-34.82$* | *169 / 297* |

### Strictly Convex Open Caps & Abstract Benchmark

| Record Category | File | $V$ ($n_{\text{rim}}$) | $F$ | $\min d_{\text{int}}$ | Stacked? | $\theta_{\min}$ | $\theta_{\max}$ | $d_{\min}/D$ ($\log_{10}$) | $P / Z$ bits |
| :--- | :--- | ---: | ---: | ---: | :---: | ---: | ---: | ---: | ---: |
| **Smallest Strictly Convex 3-Rim Cap** | [`cap_28v_3rim_stacked.json`](examples/champions/cap_28v_3rim_stacked.json) | **28** (3) | **51** | 3 | **Yes** | $0.0000^\circ$ | $179.9942^\circ$ | $2.24\times 10^{-33}$ ($-32.65$) | 145 / 381 |
| **Smallest Zero-Deg-3 3-Rim Cap** (One Ring Compact) | [`cap_31v_3rim_one_ring_zerodeg3.json`](examples/champions/cap_31v_3rim_one_ring_zerodeg3.json) | **31** (3) | **57** | **4** | No | $0.0000^\circ$ | $168.1641^\circ$ | $4.30\times 10^{-13}$ ($-12.37$) | 48 / 40 |
| **1× True-Scale Sub-170° Zero-Deg-3** (One Ring Drawable) | [`cap_57v_3rim_one_ring_truescale_170deg.json`](examples/champions/cap_57v_3rim_one_ring_truescale_170deg.json) | 57 (3) | 109 | **4** | No | $0.4897^\circ$ | **$169.9793^\circ$** | $1/595.0$ ($-2.77$) | **11 / 14** |
| **Lowest Max Angle Overall** (27-Rim, $6\times\text{MW15}$, $k=3$) | [`cap_120v_27rim_157deg_zerodeg3.json`](examples/champions/cap_120v_27rim_157deg_zerodeg3.json) | 120 (27) | 211 | **4** | No | $0.0021^\circ$ | **$157.7628^\circ$** | $3.49\times 10^{-8}$ ($-7.46$) | 27 / 24 |
| **Lowest Max Angle Plain 3-Rim** ($6\times\text{NS18}$, $k=3$) | [`cap_123v_3rim_158deg_zerodeg3.json`](examples/champions/cap_123v_3rim_158deg_zerodeg3.json) | 123 (3) | 241 | **4** | No | $0.0055^\circ$ | **$158.3342^\circ$** | $1.03\times 10^{-8}$ ($-7.99$) | 34 / 44 |
| **Compact Sub-162° Plain 3-Rim** ($6\times\text{NS13}$, $k=2$) | [`cap_93v_3rim_161deg_zerodeg3.json`](examples/champions/cap_93v_3rim_161deg_zerodeg3.json) | 93 (3) | 181 | **4** | No | $0.0251^\circ$ | $161.1727^\circ$ | $1.14\times 10^{-6}$ ($-5.94$) | 27 / 37 |
| **Best True-Scale Drawability** (Zero-Zoom 6-Rim) | [`cap_57v_6rim_drawable_zerozoom.json`](examples/champions/cap_57v_6rim_drawable_zerozoom.json) | 57 (6) | 106 | 3 | No | $0.9313^\circ$ | $176.1629^\circ$ | **$1/63.7$ ($-1.80$)** | 10 / 34 |
| **Best 3-Rim Drawability** (Regular-Triangle Tet) | [`cap_57v_3rim_drawable_regular_tet.json`](examples/champions/cap_57v_3rim_drawable_regular_tet.json) | 57 (3) | 109 | 3 | No | $1.6089^\circ$ | $176.1777^\circ$ | **$1/124.5$ ($-2.10$)** | 9 / 30 |
| **Smallest 3-Digit Integer Grid** (3-Rim, $\le 500$) | [`cap_57v_3rim_drawable_3digit_int.json`](examples/champions/cap_57v_3rim_drawable_3digit_int.json) | 57 (3) | 109 | 3 | No | $0.5667^\circ$ | $178.0908^\circ$ | $1/240.2$ ($-2.38$) | **1 (int)** / 27 |
| **Smallest 3-Digit Integer Grid** (6-Rim, $\le 950$) | [`cap_57v_6rim_drawable_3digit_int.json`](examples/champions/cap_57v_6rim_drawable_3digit_int.json) | 57 (6) | 106 | 3 | No | $0.0757^\circ$ | $179.8428^\circ$ | $1/77.6$ ($-1.89$) | **1 (int)** / 27 |
| **Most Drawable Zero-Deg-3 Cap** (NS8) | [`cap_57v_3rim_ns8_drawable_zerodeg3.json`](examples/champions/cap_57v_3rim_ns8_drawable_zerodeg3.json) | 57 (3) | 109 | **4** | No | $1.4084^\circ$ | $175.3320^\circ$ | $1/327.9$ ($-2.52$) | 9 / 17 |
| **Largest Minimum Angle $\theta_{\min}$** (F8) | [`cap_57v_3rim_f8_max_thetamin.json`](examples/champions/cap_57v_3rim_f8_max_thetamin.json) | 57 (3) | 109 | 3 | No | **$2.3773^\circ$** | $175.1882^\circ$ | $1/820.5$ ($-2.91$) | 9 / 17 |
| **Lowest Max Angle (Abstract, No Convex Lift)** | [`abstract_cap_63v_9rim_140deg.json`](examples/champions/abstract_cap_63v_9rim_140deg.json) | 63 (9) | 115 | **4** | No | $0.0017^\circ$ | **$140.2505^\circ$** | $1.10\times 10^{-9}$ ($-8.96$) | 20 / — |
| *Baseline: Barish (2026) 3-Rim Cap* | [`r0_barish_71v_3rim.json`](examples/history/r0_barish_71v_3rim.json) | *71 (3)* | *137* | *3* | *Yes* | *$0.0000^\circ$* | *$180.0000^\circ$* | *$1.52\times 10^{-35}$ ($-34.82$)* | *169 / 297* |

---

## Flagship Visualizations

### 1. Sub-160° Strictly Convex Angle Champions (`157.76°` 27-Rim & `158.33°` Plain 3-Rim)
Replacing single-collector NS8 ($165.000^\circ$ floor) with 3-wall force-child gadgets
(`MW15` and `NS18`, both $\min d_{\text{int}} = 4$, pure `edgeScore` UNSAT) cuts the
maximum triangle angle to **$157.7628^\circ$** (within $0.26^\circ$ of the proven
$157.500^\circ$ single-layer $k$-wall floor) and **$158.3342^\circ$** on a plain 3-rim cap:

| 27-Rim Record: $157.7628^\circ$ (`120v / 211f`, $6\times\text{MW15}$) | Plain 3-Rim Record: $158.3342^\circ$ (`123v / 241f`, $6\times\text{NS18}$) |
| :---: | :---: |
| ![120v 27-Rim 157.76 deg Cap](figures/cap_120v_27rim_157deg_zerodeg3.png) | ![123v 3-Rim 158.33 deg Cap](figures/cap_123v_3rim_158deg_zerodeg3.png) |
| [`SVG`](figures/cap_120v_27rim_157deg_zerodeg3.svg) · [`JSON`](examples/champions/cap_120v_27rim_157deg_zerodeg3.json) | [`SVG`](figures/cap_123v_3rim_158deg_zerodeg3.svg) · [`JSON`](examples/champions/cap_123v_3rim_158deg_zerodeg3.json) |

### 2. The "One Ring" Two-Point Zero-Deg-3 Pareto Frontier (`31v / 97v` vs. `57v` 1× True Scale)
Comparing the compact bent-arm `31v` NS8 cap ($\theta_{\max} = 168.16^\circ$, $\to$ `97v`
zero-deg-3 closed 3D lens) against the 1× true-scale `57v` regular-triangle NS8 cap
($\theta_{\max} = 169.98^\circ$, $d_{\min}/D = 1/595.0$, 11-bit $P$ / 14-bit $Z$, pure `edgeScore` UNSAT):

![One Ring 4-Objective Pareto Frontier](figures/one_ring_pareto.png)
*(Vector version: [`figures/one_ring_pareto.svg`](figures/one_ring_pareto.svg))*

![57v 1x True-Scale Sub-170 deg Zero-Deg-3 Cap](figures/cap_57v_3rim_one_ring_truescale_170deg.png)
*(Vector version: [`figures/cap_57v_3rim_one_ring_truescale_170deg.svg`](figures/cap_57v_3rim_one_ring_truescale_170deg.svg) · [`JSON`](examples/champions/cap_57v_3rim_one_ring_truescale_170deg.json))*

### 3. Smallest Strictly Convex 3-Rim Cap (`28v / 51f`, Purely Stacked → `87v / 170f` Lens in 3D)
A single bent-arm hub mechanism (`r`, pivot `l`, core helper `w_H2`, 7v pocket `H`,
macro splitter `s_l`, and 14v double-gadget `GlA`/`GlB`) proves UNSAT with just one
Mode-A hub-fan witness at `r`. Gluing a 28v top cap to a 62v 2-piece-immune bottom cap
yields the record **87-vertex / 170-face** closed strictly convex 3D polyhedron
([`polyhedron_87v_170f_lens.json`](examples/champions/polyhedron_87v_170f_lens.json)).

![28-Vertex Purely Stacked 3-Rim Cap](figures/cap_28v_3rim_stacked.png)
*(Vector version: [`figures/cap_28v_3rim_stacked.svg`](figures/cap_28v_3rim_stacked.svg))*

### 4. Zero-Zoom True-Scale Drawable Champions (`57v`, 1× Scale, No Loupes Required)
Every single vertex and triangle of both 57-vertex S8 forced-cycle caps is directly
legible at 1× true scale ($d_{\min}/D = 1/63.7$ for 6-rim; $d_{\min}/D = 1/124.5$ for
3-rim) with pure `edgeScore` Mode-A Z3 UNSAT and 9–10 bit $P$ denominators:

| 6-Rim Zero-Zoom Champion ($d_{\min}/D = 1/63.7$) | 3-Rim Regular-Triangle Champion ($d_{\min}/D = 1/124.5$) |
| :---: | :---: |
| ![57v 6-Rim Zero-Zoom Cap](figures/cap_57v_6rim_drawable_zerozoom.png) | ![57v 3-Rim Regular-Tet Cap](figures/cap_57v_3rim_drawable_regular_tet.png) |
| [`SVG`](figures/cap_57v_6rim_drawable_zerozoom.svg) · [`JSON`](examples/champions/cap_57v_6rim_drawable_zerozoom.json) | [`SVG`](figures/cap_57v_3rim_drawable_regular_tet.svg) · [`JSON`](examples/champions/cap_57v_3rim_drawable_regular_tet.json) |

---

## Independent Verification

[`verify/verify_all.py`](verify/verify_all.py) is completely standalone and performs
**100% exact Python `fractions.Fraction` arithmetic** (zero float64 screening).

### Quick Verification (stdlib only — ~21 seconds for all 32 JSONs)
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

# Verify flagship champions (seconds to ~2 minutes each)
python verify/verify_all.py --full examples/champions/polyhedron_87v_170f_lens.json
python verify/verify_all.py --full examples/champions/polyhedron_97v_190f_one_ring_zerodeg3.json
python verify/verify_all.py --full examples/champions/cap_31v_3rim_one_ring_zerodeg3.json
python verify/verify_all.py --full examples/champions/cap_57v_3rim_one_ring_truescale_170deg.json
python verify/verify_all.py --full examples/champions/cap_120v_27rim_157deg_zerodeg3.json
python verify/verify_all.py --full examples/champions/cap_28v_3rim_stacked.json
```

---

## Repository Layout

```text
.
├── README.md                    # Overview, Master Record Holders, figures, verification guide
├── catalog.json                 # Auto-generated exact metrics table for all 32 verified JSONs
├── docs/
│   └── PROGRESSION.md           # Research chronicle (Rounds 0–5) + structural theorems
├── verify/
│   └── verify_all.py            # Standalone 100% exact-Fraction + Z3 verifier (--quick / --full)
├── examples/
│   ├── champions/               # 17 flagship verified record holders (caps + closed 3D polyhedra)
│   └── history/                 # 15 verified historical stepping stones (Rounds 0–4)
└── figures/
    ├── render_figures.py        # Reproduces cap_28v_3rim_stacked and progression_pareto
    ├── progression_pareto.{png,svg}
    ├── one_ring_pareto.{png,svg}
    ├── cap_57v_3rim_one_ring_truescale_170deg.{png,svg}
    ├── cap_120v_27rim_157deg_zerodeg3.{png,svg}
    ├── cap_123v_3rim_158deg_zerodeg3.{png,svg}
    ├── cap_28v_3rim_stacked.{png,svg}
    ├── cap_57v_6rim_drawable_zerozoom.{png,svg}
    ├── cap_57v_3rim_drawable_regular_tet.{png,svg}
    └── cap_57v_3rim_165deg_zerodeg3.{png,svg}
```

For the full round-by-round research chronicle, historical stepping stones, and
structural minimality/obstruction theorems (including the Bent-Arm $\rho$-Wall Theorem,
Multi-Wall `NS_{5k+3}`/`MW_{4k+3}` families, and $157.500^\circ$ Single-Layer $k$-Wall
Lower Bound Theorem), see [`docs/PROGRESSION.md`](docs/PROGRESSION.md).
