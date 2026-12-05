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

## Round 6 Highlights

- **Zero-Splitter Strictly Convex Caps (`54v` 3-Rim & `51v` 6-Rim):** Eliminating macro splitters entirely yields two new compact, true-scale, pure-`edgeScore` Mode-A UNSAT strictly convex caps:
  - [`cap_54v_3rim_nosplitter_ns8_spread.json`](examples/champions/cap_54v_3rim_nosplitter_ns8_spread.json): **`54v / 103f`**, 3-rim, **zero splitters**, **zero degree-3 vertices** ($\min d_{\text{int}} = 4$), $d_{\min}/D = 1/396.0$ ($\log_{10} = -2.60$), **10-bit $P$ / 24-bit $Z$**, pure `edgeScore` UNSAT.
  - [`cap_51v_6rim_nosplitter_barish7.json`](examples/champions/cap_51v_6rim_nosplitter_barish7.json): **`51v / 94f`**, 6-rim, **zero splitters**, $d_{\min}/D = 1/483.1$ ($\log_{10} = -2.68$), **11-bit $P$ / 30-bit $Z$**, pure `edgeScore` UNSAT.
- **Polished `31v` Zero-Deg-3 Compact Champion (`6.0×` Tighter Curvature Ratio):** [`cap_31v_3rim_one_ring_zerodeg3.json`](examples/champions/cap_31v_3rim_one_ring_zerodeg3.json) supersedes the Round 5 31v cap (archived at [`r5_cap_31v_3rim_one_ring_zerodeg3.json`](examples/history/r5_cap_31v_3rim_one_ring_zerodeg3.json)), tightening $\kappa_{\max}/\kappa_{\min}$ from $2.36 \times 10^8$ down to **`3.96 × 10⁷`** ($6.0\times$ tighter) and reducing $\theta_{\max}$ to **`168.0213°`** with 47-bit $P/Z$.
- **Abstract / Non-Barish Benchmarks (Clearly Separated Below):**
  - **100% Blind-Discovered Zero-Deg-3 3-Rim Cap:** [`abstract_cap_42v_3rim_blind_deg4.json`](examples/champions/abstract_cap_42v_3rim_blind_deg4.json) (`42v / 79f`, zero Barish pockets, $\min d_{\text{int}} = 4$, $d_{\min}/D = 1/153.3$, $\theta \in [0.78^\circ, 174.92^\circ]$, Mode-B UNSAT with abstract weights).
  - **Widest `22v` Zero-Deg-3 Abstract Cap:** [`abstract_cap_22v_4rim_spread_deg4.json`](examples/champions/abstract_cap_22v_4rim_spread_deg4.json) (`22v / 38f`, $\min d_{\text{int}} = 4$, $d_{\min}/D = 1/49.8$ — **7.5× wider** than Round 2's 22v cap, Mode-B UNSAT with abstract weights).
  - **Flat-Rim Concave-Liftable Clamshell Open-Spiral:** [`abstract_cap_55v_4rim_clamshell_spiral.json`](examples/champions/abstract_cap_55v_4rim_clamshell_spiral.json) (`55v / 104f`, pocket-free 3-Clamshell Open-Spiral, exact flat-rim strictly concave geometric lift verified on all 5,408 face-vertex pairs, $\theta \in [1.01^\circ, 169.89^\circ]$, Mode-B UNSAT with abstract peak weights).
- **Four Structural & Obstruction Theorems:** Round 6 also establishes sharp negative/landscape boundaries — finite-height 3D tallness helping unfolding (`19×–124×`, universal `cut_rim_entries = 1` cracked-shell escape), open-spiral Maxwell–Cremona obstructions (Direct-Edge Twin-Peak Escape, `BG82` 189/191 Penrose staircase, Outward Curvature-Amplification Law), the blind small-blocker threshold (`k = 4` SAT vs. `k = 5, 6` abstract Mode-B UNSAT with 83 blind gadgets vs. Maxwell–Cremona strict-convex barrier), and the Mode-B Straight-Spoke Lemma & `< 30°` Blocking-Wedge Concavity ceiling — documented in [`docs/PROGRESSION.md`](docs/PROGRESSION.md).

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
     ($31\text{v} / 57\text{f}$, polished in Round 6 to $\theta_{\max} = 168.02^\circ$ and $\kappa_{\max}/\kappa_{\min} = 3.96\times 10^7$)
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

### Strictly Convex Open Caps

| Record Category | File | $V$ ($n_{\text{rim}}$) | $F$ | $\min d_{\text{int}}$ | Stacked? | $\theta_{\min}$ | $\theta_{\max}$ | $d_{\min}/D$ ($\log_{10}$) | $P / Z$ bits |
| :--- | :--- | ---: | ---: | ---: | :---: | ---: | ---: | ---: | ---: |
| **Smallest Strictly Convex 3-Rim Cap** | [`cap_28v_3rim_stacked.json`](examples/champions/cap_28v_3rim_stacked.json) | **28** (3) | **51** | 3 | **Yes** | $0.0000^\circ$ | $179.9942^\circ$ | $2.24\times 10^{-33}$ ($-32.65$) | 145 / 381 |
| **Smallest Zero-Deg-3 3-Rim Cap** (R6 Polished, $\kappa_r=3.96\times 10^7$) | [`cap_31v_3rim_one_ring_zerodeg3.json`](examples/champions/cap_31v_3rim_one_ring_zerodeg3.json) | **31** (3) | **57** | **4** | No | $0.0000^\circ$ | $168.0213^\circ$ | $4.48\times 10^{-13}$ ($-12.35$) | 47 / 47 |
| **Smallest Zero-Splitter 6-Rim Cap** (Barish7, pure `edgeScore`) | [`cap_51v_6rim_nosplitter_barish7.json`](examples/champions/cap_51v_6rim_nosplitter_barish7.json) | **51** (6) | **94** | 3 | No | $0.0549^\circ$ | $179.4237^\circ$ | $1/483.1$ ($-2.68$) | 11 / 30 |
| **Smallest Zero-Splitter Zero-Deg-3 Cap** (3-Rim NS8, pure `edgeScore`) | [`cap_54v_3rim_nosplitter_ns8_spread.json`](examples/champions/cap_54v_3rim_nosplitter_ns8_spread.json) | **54** (3) | **103** | **4** | No | $0.2640^\circ$ | $179.4493^\circ$ | $1/396.0$ ($-2.60$) | **10 / 24** |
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

### 1. Round 6 Zero-Splitter Strictly Convex Cap (`54v / 103f`, Zero-Deg-3) & Non-Barish Abstract Benchmarks
Eliminating all macro splitters produces the strictly convex `54v / 103f` zero-deg-3 NS8 cap ($d_{\min}/D = 1/396.0$, 10b/24b, pure `edgeScore` UNSAT), while blind search and Clamshell Open-Spiral constructions chart the non-Barish abstract landscape:

| Strictly Convex: Zero-Splitter `54v` NS8 ($d_{\min}/D = 1/396$) | Abstract (Blind): `42v` 3-Rim Zero-Deg-3 ($d_{\min}/D = 1/153$) |
| :---: | :---: |
| ![54v Zero-Splitter Zero-Deg-3 NS8 Cap](figures/cap_54v_3rim_nosplitter_ns8_spread.png) | ![42v Blind-Discovered Zero-Deg-3 3-Rim Cap](figures/abstract_cap_42v_3rim_blind_deg4.png) |
| [`SVG`](figures/cap_54v_3rim_nosplitter_ns8_spread.svg) · [`JSON`](examples/champions/cap_54v_3rim_nosplitter_ns8_spread.json) | [`SVG`](figures/abstract_cap_42v_3rim_blind_deg4.svg) · [`JSON`](examples/champions/abstract_cap_42v_3rim_blind_deg4.json) |

| Abstract (Spread): `22v` 4-Rim Zero-Deg-3 ($d_{\min}/D = 1/49.8$) | Abstract (Open-Spiral): `55v` 3-Clamshell ($\theta_{\max} = 169.89^\circ$) |
| :---: | :---: |
| ![22v 4-Rim Spread Champion](figures/abstract_cap_22v_4rim_spread_deg4.png) | ![55v 3-Clamshell Open-Spiral Cap](figures/abstract_cap_55v_4rim_clamshell_spiral.png) |
| [`SVG`](figures/abstract_cap_22v_4rim_spread_deg4.svg) · [`JSON`](examples/champions/abstract_cap_22v_4rim_spread_deg4.json) | [`SVG`](figures/abstract_cap_55v_4rim_clamshell_spiral.svg) · [`JSON`](examples/champions/abstract_cap_55v_4rim_clamshell_spiral.json) |

### 2. Sub-160° Strictly Convex Angle Champions (`157.76°` 27-Rim & `158.33°` Plain 3-Rim)
Replacing single-collector NS8 ($165.000^\circ$ floor) with 3-wall force-child gadgets
(`MW15` and `NS18`, both $\min d_{\text{int}} = 4$, pure `edgeScore` UNSAT) cuts the
maximum triangle angle to **$157.7628^\circ$** (within $0.26^\circ$ of the proven
$157.500^\circ$ single-layer $k$-wall floor) and **$158.3342^\circ$** on a plain 3-rim cap:

| 27-Rim Record: $157.7628^\circ$ (`120v / 211f`, $6\times\text{MW15}$) | Plain 3-Rim Record: $158.3342^\circ$ (`123v / 241f`, $6\times\text{NS18}$) |
| :---: | :---: |
| ![120v 27-Rim 157.76 deg Cap](figures/cap_120v_27rim_157deg_zerodeg3.png) | ![123v 3-Rim 158.33 deg Cap](figures/cap_123v_3rim_158deg_zerodeg3.png) |
| [`SVG`](figures/cap_120v_27rim_157deg_zerodeg3.svg) · [`JSON`](examples/champions/cap_120v_27rim_157deg_zerodeg3.json) | [`SVG`](figures/cap_123v_3rim_158deg_zerodeg3.svg) · [`JSON`](examples/champions/cap_123v_3rim_158deg_zerodeg3.json) |

### 3. The "One Ring" Two-Point Zero-Deg-3 Pareto Frontier (`31v / 97v` vs. `57v` 1× True Scale)
Comparing the compact bent-arm `31v` NS8 cap (polished in Round 6 to $\theta_{\max} = 168.02^\circ$ and $\kappa_{\max}/\kappa_{\min} = 3.96\times 10^7$, $\to$ `97v`
zero-deg-3 closed 3D lens) against the 1× true-scale `57v` regular-triangle NS8 cap
($\theta_{\max} = 169.98^\circ$, $d_{\min}/D = 1/595.0$, 11-bit $P$ / 14-bit $Z$, pure `edgeScore` UNSAT):

![One Ring 4-Objective Pareto Frontier](figures/one_ring_pareto.png)
*(Vector version: [`figures/one_ring_pareto.svg`](figures/one_ring_pareto.svg))*

![57v 1x True-Scale Sub-170 deg Zero-Deg-3 Cap](figures/cap_57v_3rim_one_ring_truescale_170deg.png)
*(Vector version: [`figures/cap_57v_3rim_one_ring_truescale_170deg.svg`](figures/cap_57v_3rim_one_ring_truescale_170deg.svg) · [`JSON`](examples/champions/cap_57v_3rim_one_ring_truescale_170deg.json))*

### 4. Smallest Strictly Convex 3-Rim Cap (`28v / 51f`, Purely Stacked → `87v / 170f` Lens in 3D)
A single bent-arm hub mechanism (`r`, pivot `l`, core helper `w_H2`, 7v pocket `H`,
macro splitter `s_l`, and 14v double-gadget `GlA`/`GlB`) proves UNSAT with just one
Mode-A hub-fan witness at `r`. Gluing a 28v top cap to a 62v 2-piece-immune bottom cap
yields the record **87-vertex / 170-face** closed strictly convex 3D polyhedron
([`polyhedron_87v_170f_lens.json`](examples/champions/polyhedron_87v_170f_lens.json)).

![28-Vertex Purely Stacked 3-Rim Cap](figures/cap_28v_3rim_stacked.png)
*(Vector version: [`figures/cap_28v_3rim_stacked.svg`](figures/cap_28v_3rim_stacked.svg))*

### 5. Zero-Zoom True-Scale Drawable Champions (`57v`, 1× Scale, No Loupes Required)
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

### Quick Verification (stdlib only — ~22 seconds for all 38 JSONs)
Verifies manifold topology (Euler characteristic), strict CCW orientation, all
$F(V - 3)$ exact global strict concavity inequalities (open caps and geometric lifts),
all $F(V - 3)$ exact 3D strict half-space inequalities (closed polyhedra), exact
cap-to-3D coordinate consistency, positive exact Gaussian curvatures $\kappa_z > 0$,
and reproduces [`catalog.json`](catalog.json):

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
python verify/verify_all.py --full examples/champions/cap_54v_3rim_nosplitter_ns8_spread.json
python verify/verify_all.py --full examples/champions/cap_31v_3rim_one_ring_zerodeg3.json
python verify/verify_all.py --full examples/champions/polyhedron_87v_170f_lens.json
python verify/verify_all.py --full examples/champions/polyhedron_97v_190f_one_ring_zerodeg3.json
python verify/verify_all.py --full examples/champions/cap_57v_3rim_one_ring_truescale_170deg.json
python verify/verify_all.py --full examples/champions/cap_120v_27rim_157deg_zerodeg3.json
python verify/verify_all.py --full examples/champions/cap_28v_3rim_stacked.json
```

---

## Repository Layout

```text
.
├── README.md                    # Overview, Master Record Holders, figures, verification guide
├── catalog.json                 # Auto-generated exact metrics table for all 38 verified JSONs
├── docs/
│   └── PROGRESSION.md           # Research chronicle (Rounds 0–6) + structural & obstruction theorems
├── verify/
│   └── verify_all.py            # Standalone 100% exact-Fraction + Z3 verifier (--quick / --full)
├── examples/
│   ├── champions/               # 22 flagship verified record holders (convex caps, closed 3D, abstract benchmarks)
│   └── history/                 # 16 verified historical stepping stones (Rounds 0–5)
└── figures/
    ├── render_figures.py        # Reproduces cap_28v_3rim_stacked and progression_pareto
    ├── progression_pareto.{png,svg}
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
structural minimality/obstruction theorems (Rounds 0–6, including the Bent-Arm
$\rho$-Wall Theorem, Multi-Wall `NS_{5k+3}`/`MW_{4k+3}` families, $157.500^\circ$
Single-Layer $k$-Wall Lower Bound, Open-Spiral Maxwell–Cremona obstructions, blind
small-blocker thresholds, and Mode-B Straight-Spoke Lemma), see
[`docs/PROGRESSION.md`](docs/PROGRESSION.md).
