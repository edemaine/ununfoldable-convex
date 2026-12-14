# Ununfoldable Convex Polyhedra: More Counterexamples to Dürer's Conjecture

[**Web Page**](https://edemaine.github.io/ununfoldable-convex/) · [**Interactive 3D Viewer**](https://edemaine.github.io/ununfoldable-convex/viewer/)

An ***edge unfolding*** (or ***net***) of a convex polyhedron cuts along a
subset of its edges so that the surface unfolds flat into the plane as a single
connected piece without overlap (the cut edges form a spanning tree of the
vertices, and the interiors of the unfolded faces are pairwise disjoint).
***Dürer's conjecture*** (formalized by Shephard in 1975) asked whether every
convex polyhedron admits a non-overlapping edge unfolding; a polyhedron that
does not is ***ununfoldable***.

In 2026, **Robert D. Barish**
([RBarish-UTokyo/Durer-Counterexample-Lean4](https://github.com/RBarish-UTokyo/Durer-Counterexample-Lean4))
disproved Dürer's conjecture by constructing the first ununfoldable convex
polyhedron, verified in Lean 4: a 276-vertex strictly convex polyhedron. His
construction starts with a ***cap***—a strictly convex triangulated polyhedral
surface homeomorphic to a disk and bounded by a polygonal ***rim***. Barish
constructed a 71-vertex shallow cap that is itself ununfoldable as a single
piece, and glued four copies onto the faces of a tetrahedron to form a closed
ununfoldable polyhedron. Independently, **Takumi Shiota and Tonan Kamata**
([ShiotaTakumi/ConvexUnunfoldablePolyhedra](https://github.com/ShiotaTakumi/ConvexUnunfoldablePolyhedra))
constructed smaller ununfoldable convex polyhedra ranging from 168 down to 100
vertices (120 non-triangular faces; proof drafts), and subsequently combined
two cap templates from this repository (our 28-vertex stacked cap and
8-interior-vertex blocker) in their 2-strong + 2-weak tetrahedron frame to
obtain a **70-vertex, 136-triangle** polyhedron (proof draft) and a
**70-vertex, 88-face** non-triangulated polyhedron ($s = 2^{-528}$, $\min\deg = 3$)
verified directly on the whole solid via 107,706 overlapping face paths and ZDD
spanning-tree counting ([Zenodo v1.0.0](https://doi.org/10.5281/zenodo.25008386)).

Building on Barish's breakthrough, this repository contains more
machine-verified ununfoldable strictly convex triangulated caps and closed 3D
polyhedra, optimizing along several geometric and combinatorial metrics:

- ***Combinatorial complexity*** ($V$, $F$, $n_{\text{rim}}$): Number of
  vertices $V$ and triangular faces $F$. For caps, $n_{\text{rim}}$ is the
  number of boundary vertices along the rim. Minimizing $V$ and $F$ yields
  simpler examples that are easier to analyze, verify, and construct.
- ***Minimum vertex degree*** ($\min\deg$, $\min d_{\text{int}}$): Minimum
  number of incident edges at any vertex (or any interior vertex of a cap).
  Achieving $\min\deg = 4$ eliminates all degree-3 vertices (making the
  polyhedron ***non-stacked***).
- ***3D height*** ($Z_{\max}/D$, $H/D$), ***volume***, and ***cap curvature***
  ($\Theta_{\text{cap}}$): For a cap mounted on a base triangle of diameter $D$,
  $Z_{\max}/D$ is the maximum orthogonal height above the rim plane divided by
  $D$; for a 2-cap lens, $H/D$ is the total thickness divided by $D$. Volume is
  measured as a multiple of the underlying flat-faced regular tetrahedron, and
  $\Theta_{\text{cap}} = \sum_v K_v$ is the sum of Gaussian curvatures (angle
  defects) over the cap's interior vertices. Whereas Barish's original
  construction is microscopically shallow ($s = 2^{-32768}$), maximizing these
  quantities produces visibly domed 3D shapes that can be seen and fabricated at
  true scale without height exaggeration.
- ***Minimum dihedral bend angle*** ($\delta_{\min}$) and ***curvature ratio***
  ($\kappa$): $\delta_{\min}$ is the smallest exterior dihedral angle
  ($180^\circ$ minus the interior dihedral angle) across any interior edge of a
  cap, and $\kappa = K_{\max}/K_{\min}$ is the ratio between the largest and
  smallest interior vertex angle defects. Larger $\delta_{\min}$ gives sharper,
  more visible creases rather than nearly coplanar faces, while smaller $\kappa$
  reduces extreme scale hierarchies between vertices (down from
  $\kappa \approx 10^{89}$ in Barish's baseline).
- ***Feature size*** ($f_{\min}/D$) and ***minimum vertex separation***
  ($d_{\min}/D$, written $d/D$): Feature size $f_{\min}/D = \min_{v \notin e}
  \operatorname{dist}(v, \overline{e})/D$ is the shortest Euclidean distance
  between any vertex $v$ and any non-incident edge segment $\overline{e}$,
  divided by the diameter $D$ (in 3D for closed polyhedra, or in the 2D base
  projection for shallow caps). It strictly bounds both vertex separation
  ($f_{\min} \le d_{\min}$) and triangle thinness (preventing near-collinear
  sliver triangles that merge visually or during fabrication). Maximizing
  $f_{\min}/D$ and $d_{\min}/D$ avoids deeply nested microscopic features
  ($f_{\min}/D = 3.9 \times 10^{-51}$, $d_{\min}/D = 1.5 \times 10^{-35}$ in
  Barish's baseline), so vertices and edges remain cleanly separated enough to
  draw, score, and physically fabricate.
- ***Minimum and maximum face angles*** ($\theta_{\min}$, $\theta_{\max}$,
  $\theta_{\max}^{3\text{D}}$): Smallest and largest interior angles across all
  triangular faces (in 3D for closed polyhedra, or in the 2D base projection
  for shallow caps). Keeping angles away from $0^\circ$ and $180^\circ$ avoids
  thin sliver triangles, improves geometric conditioning, and tests how close
  ununfoldable polyhedra can get to well-shaped or acute triangulations.

Every example is stored in [`examples/`](examples/) with exact rational (or
integer) coordinates and checked by [standalone verifiers](verify/) using the
[Z3](https://github.com/Z3Prover/z3) SMT solver together with exact rational
arithmetic ([`Fraction`](https://docs.python.org/3/library/fractions.html)) and
200-to-266-bit outward-rounded interval arithmetic
([`mpmath.iv`](https://mpmath.org/doc/current/contexts.html#interval-arithmetic-iv)),
without relying on floating-point approximations. In addition, twelve flagship
counterexamples are independently
[machine-verified in Lean 4](#4-lean-4-formal-verification-lean)
([`ChallengeResults.lean`](lean/Durer/ChallengeResults.lean)) with zero `sorry`
and only standard Lean axioms.

The repository also includes an
[interactive 3D viewer](https://edemaine.github.io/ununfoldable-convex/viewer/),
[3D-printable meshes and paper-craft layouts](models/), and
[vector figures](figures/).

For the full chronological round-by-round history, historical stepping stones ([`examples/history/`](examples/history/)), and proved minimality/obstruction theorems, see [`docs/PROGRESSION.md`](docs/PROGRESSION.md). Complete auto-generated metrics for all 140 verified JSON files live in [`catalog.json`](catalog.json).

---

## Highlights

### 1. Largest Feature Size in Macroscopic 3D (220 vertices, 436 faces)

Replacing two interior edges inside each 7-vertex `Barish7` gadget creates the
non-stacked roof gadget **`TwinPeak7`** (still 7 interior vertices, $\min\deg = 3$),
breaking `Barish7`'s symmetric stacked ceiling by nearly $3\times$. Combining
`TwinPeak7` with flipped-collar corner-extended packing pushes true 1:1 scale
3D feature size to $f_{\min}/D = 1/124$ (over 48 orders of magnitude wider than
Barish's $3.9 \times 10^{-51}$ baseline, $3.1\times$ wider than our Round 14
`Barish7` record, and $11.9\times$ wider than our zero-deg-3 record), with 3D
vertex separation $d_{\min}/D = 1/84.3$, dome height $Z_{\max}/D = 1/66.7$
($1.08\times$ flat-tet volume), and zero vertex-fan overlap witnesses—certified
finite-Z directly at its exact rational 3D coordinates. ([3D viewer](https://edemaine.github.io/ununfoldable-convex/viewer/?model=polyhedron_220v_436f_r15_tp7_maxfmin_zm015_certified) · [STL](models/polyhedron_220v_r15_tp7_maxfmin_zm015_1to1_100mm.stl) · [JSON](examples/champions/polyhedron_220v_436f_r15_tp7_maxfmin_zm015_certified.json) · [Cap SVG](models/cap_57v_r15_tp7_maxfmin_zm015_raw_hairline.svg) · [Lean 4](lean/Durer/Champions/Tet220TwinPeak.lean); see also the visibly domed 1/20-height `TwinPeak7` companion with every 3D face angle strictly $> 1^\circ$ at $f_{\min}/D = 1/135$, $d_{\min}/D = 1/83.5$, $Z_{\max}/D = 1/20.0$ ($1.25\times$ vol): [3D viewer](https://edemaine.github.io/ununfoldable-convex/viewer/?model=polyhedron_220v_436f_r15_tp7_domed_zm050_certified) · [STL](models/polyhedron_220v_r15_tp7_domed_zm050_1to1_100mm.stl) · [JSON](examples/champions/polyhedron_220v_436f_r15_tp7_domed_zm050_certified.json); the visibly taller domed companion holding the all-time 3D vertex-separation record at $d_{\min}/D = 1/78.0$, $f_{\min}/D = 1/455$, $Z_{\max}/D = 1/12.5$: [3D viewer](https://edemaine.github.io/ununfoldable-convex/viewer/?model=polyhedron_220v_436f_r14_t3_domed_zm080_certified) · [STL](models/polyhedron_220v_r14_t3_domed_zm080_1to1_100mm.stl) · [JSON](examples/champions/polyhedron_220v_436f_r14_t3_domed_zm080_certified.json); and the shallow 12-rim `TwinPeak7` cap holding both the all-time 2D feature-size and 2D vertex-separation records at $f_{\min}/D = 1/70.9$, $d_{\min}/D = 1/46.6$: [3D viewer](https://edemaine.github.io/ununfoldable-convex/viewer/?model=cap_57v_12rim_tp7_max_feature) · [SVG](figures/examples/cap_57v_12rim_tp7_max_feature.svg) · [JSON](examples/champions/cap_57v_12rim_tp7_max_feature.json) · [Lean 4](lean/Durer/Champions/Cap57TwinPeak.lean))

![Largest 3D Feature Size Polyhedron](figures/examples/polyhedron_220v_436f_r15_tp7_maxfmin_zm015_certified.svg)

### 2. Symmetric Twin-Wing Polyhedron & Largest Minimum Face Angle in 3D (220 vertices, 436 faces)

Allowing degree-3 vertices ($\min\deg = 3$) yields an $A_4$-symmetric domed
tetrahedron whose caps have bilaterally balanced twin-wing fans radiating from
a clean central equilateral triangle. Every 3D triangular face has all angles
at least $\theta_{\min} = 2.17^\circ$ (and at most $174.83^\circ$), with
true-scale 3D dome height $Z_{\max}/D = 1/13.5$ and vertex separation
$d_{\min}/D = 1/425$, certified finite-Z with zero vertex-fan witnesses. ([3D viewer](https://edemaine.github.io/ununfoldable-convex/viewer/?model=polyhedron_220v_436f_f8_r9_physical_certified) · [STL](models/polyhedron_220v_f8_r9_physical_1to1_100mm.stl) · [JSON](examples/champions/polyhedron_220v_436f_f8_r9_physical_certified.json); see also the shallow twin-wing equilateral cap reaching $d_{\min}/D = 1/101.1$: [3D viewer](https://edemaine.github.io/ununfoldable-convex/viewer/?model=cap_57v_3rim_s8_equil_spread) · [SVG](figures/examples/cap_57v_3rim_s8_equil_spread.svg) · [JSON](examples/champions/cap_57v_3rim_s8_equil_spread.json) · [Lean 4](lean/Durer/Champions/Cap57Spread.lean))

![Largest Minimum Face Angle in Macroscopic 3D](figures/examples/polyhedron_220v_436f_f8_r9_physical_certified.svg)

### 3. Tallest Macroscopic 3D Dome (196 vertices, 388 faces)

Gluing four 51-vertex caps onto a regular tetrahedron pushes true-scale 3D dome
height to $Z_{\max}/D = 0.2360 \approx 1/4.24$—more than doubling the volume of
the underlying flat tetrahedron ($2.174\times$, total cap curvature
$\Theta_{\text{cap}} = 41.0^\circ$)—while staying under 200 vertices with
$\min\deg = 4$ and requiring zero vertex-fan overlap witnesses. ([3D viewer](https://edemaine.github.io/ununfoldable-convex/viewer/?model=polyhedron_196v_ns7_r12_sub200_zm2360_certified) · [STL](models/polyhedron_196v_ns7_r12_sub200_zm2360_1to1_100mm.stl) · [JSON](examples/champions/polyhedron_196v_ns7_r12_sub200_zm2360_certified.json) · [Cap SVG](models/cap_51v_ns7_r12_sub200_zm2360_100mm_raw_hairline.svg) · [Lean 4](lean/Durer/Champions/Tet196SuperDome.lean))

![Tallest Macroscopic 3D Dome](figures/examples/polyhedron_196v_ns7_r12_sub200_zm2360_certified.svg)

### 4. Smallest 2-Cap Lens Polyhedron (87 vertices, 170 faces)

Cuts Barish's 276 vertices by more than $3\times$ while eliminating every
degree-3 vertex ($\min\deg = 4$) and achieving finite height ($H/D = 2.51 \times 10^{-10}$).
Instead of four copies on a tetrahedron (which yields 104 vertices using the
28-vertex cap), pairing the 28-vertex top cap with a 62-vertex bottom cap in an
asymmetric 2-cap lens reaches 87 vertices, certified finite-Z at 266-bit
interval precision and formalized in Lean 4 (also refuting the Strong Flat Dürer
Conjecture). (Shiota and Kamata subsequently reused our 28-vertex stacked cap
and the 8-interior-vertex blocker from this 87-vertex solid to reach 70 vertices
with $\min\deg = 3$ and $s = 2^{-528}$, and our table below includes a
Lean-verified 70-vertex zero-degree-3 finite-Z tetrahedron built via a
curvature-invariant linear tilt.) ([3D viewer](https://edemaine.github.io/ununfoldable-convex/viewer/?model=polyhedron_87v_170f_zerodeg3_r12_finite_z_certified) · [STL](models/polyhedron_87v_170f_zerodeg3_r12_finite_z_certified_1to1_100mm.stl) · [JSON](examples/champions/polyhedron_87v_170f_zerodeg3_r12_finite_z_certified.json) · [28-Vertex Cap SVG](figures/examples/cap_28v_3rim_zerodeg3.svg) · [Lean 4](lean/Durer/Champions/Lens87ZeroDeg3.lean))

![Smallest Closed 3D Polyhedron (2-Cap Lens)](figures/examples/polyhedron_87v_170f_zerodeg3_r12_finite_z_certified.svg)

### 5. Lowest Maximum Face Angle in Macroscopic 3D (364 vertices, 724 faces, $\theta_{\max}^{3\text{D}} = 164.59^\circ$)

Keeps every 3D triangle angle below $164.59^\circ$ at macroscopic finite height
($Z_{\max}/D = 1/51.7$, $d_{\min}/D = 1/1{,}803$, $\min\deg = 4$). Pushing
further with a larger 2,116-vertex regular tetrahedron reaches
$\theta_{\max}^{3\text{D}} = 151.85^\circ$, within $1.85^\circ$ of a proved
$150^\circ$ barrier for these local constructions. ([3D viewer](https://edemaine.github.io/ununfoldable-convex/viewer/?model=polyhedron_flagship2_93v_364v_sub165_certified) · [STL](models/polyhedron_flagship2_93v_364v_sub165_truescale_1to1.stl) · [JSON](examples/champions/polyhedron_flagship2_93v_364v_sub165_certified.json) · [2,116-Vertex SVG](figures/examples/polyhedron_2116v_4228f_regtet_snsfq86_k16d6_151deg.svg) · [2,116-Vertex Lean 4](lean/Durer/Champions/Tet2116LowAngle.lean))

![Lowest Maximum Face Angle (Macroscopic Finite-Z)](figures/examples/polyhedron_flagship2_93v_364v_sub165_certified.svg)

---

## Current Best Results

Closed ununfoldable polyhedra in this repository are assembled by gluing caps
onto the four faces of a regular tetrahedron or pairing two caps into an
asymmetric 2-cap lens.

![Verified Record Progression](figures/progression_pareto.svg)

### Closed Strictly Convex 3D Polyhedra

All polyhedra below are verified strictly convex via exact 3D half-space
inequalities. Entries marked ***finite-Z*** are certified ununfoldable directly
at their literal 3D coordinates $Q_i \in \mathbb{Q}^3$ via 200-to-266-bit
outward-rounded `mpmath.iv` and Z3 CEGAR (rather than only in the shallow
$s \to 0^+$ limit). Click `3D viewer` to inspect any example with edges, cap
coloring, and adjustable height scaling in the
[interactive 3D viewer](https://edemaine.github.io/ununfoldable-convex/viewer/),
or click `STL` for the 3D-printable mesh.

| Record Category | $V$ | $F$ | $\min\deg$ | $\theta_{\max}^{3\text{D}}$ | Key Metric | Lean 4 | Figure | Files |
| :--- | ---: | ---: | ---: | ---: | :--- | :---: | :---: | :--- |
| **Fewest Faces Overall (Non-Triangulated)** (2-strong + 2-weak tet, finite-Z) | **70** | **78**<br>(28△ 42□ 8⬠) | 3 | $179.99^\circ$ | $E=146$, $Z_{\text{strong}}/D = 6.21\times 10^{-16}$, $Z_{\text{weak}}/D = 9.81\times 10^{-7}$ (47 weak paths, 120-dps `iv`) | [✓](lean/Durer/Champions/Tet70Faces78.lean)<br>exact $\mathbb{Q}$ | <a href="figures/examples/polyhedron_70v_78f_r18_finite_z_certified.svg"><img src="figures/examples/polyhedron_70v_78f_r18_finite_z_certified.svg" width="220" alt="70-vertex 78-face polygonal tetrahedron"></a> | [3D viewer](https://edemaine.github.io/ununfoldable-convex/viewer/?model=polyhedron_70v_78f_r18_finite_z_certified)<br>[SVG](figures/examples/polyhedron_70v_78f_r18_finite_z_certified.svg) · [STL](models/polyhedron_70v_78f_r18_finite_z_certified_1to1_100mm.stl) · [OBJ](models/polyhedron_70v_78f_r18_finite_z_certified_1to1_100mm.obj)<br>[JSON](examples/champions/polyhedron_70v_78f_r18_finite_z_certified.json) |
| **Smallest Zero-Deg-3 & Triangulated Polyhedron** (2-strong + 2-weak tet, finite-Z) | **70** | **136** | **4** | $179.99^\circ$ | $Z_{\text{strong}}/D = 7.78\times 10^{-14}$, $Z_{\text{weak}}/D = 9.81\times 10^{-7}$ (63 weak paths, 120-dps `iv`) | [✓](lean/Durer/Champions/Tet70ZeroDeg3.lean)<br>exact $\mathbb{Q}$ | <a href="figures/examples/polyhedron_70v_136f_zerodeg3_r16_finite_z_certified.svg"><img src="figures/examples/polyhedron_70v_136f_zerodeg3_r16_finite_z_certified.svg" width="220" alt="70-vertex zero-deg-3 tetrahedron"></a> | [3D viewer](https://edemaine.github.io/ununfoldable-convex/viewer/?model=polyhedron_70v_136f_zerodeg3_r16_finite_z_certified)<br>[SVG](figures/examples/polyhedron_70v_136f_zerodeg3_r16_finite_z_certified.svg) · [STL](models/polyhedron_70v_136f_zerodeg3_r16_finite_z_certified_1to1_100mm.stl)<br>[JSON](examples/champions/polyhedron_70v_136f_zerodeg3_r16_finite_z_certified.json) |
| **Smallest 2-Cap Lens Polyhedron** (zero-deg-3, finite-Z) | **87** | **170** | **4** | $179.99^\circ$ | $H/D = 2.51 \times 10^{-10}$ (266b `iv`, 5/5 cases) | [✓](lean/Durer/Champions/Lens87ZeroDeg3.lean)<br>$s \to 0^+$ | <a href="figures/examples/polyhedron_87v_170f_zerodeg3_r12_finite_z_certified.svg"><img src="figures/examples/polyhedron_87v_170f_zerodeg3_r12_finite_z_certified.svg" width="220" alt="87-vertex lens"></a> | [3D viewer](https://edemaine.github.io/ununfoldable-convex/viewer/?model=polyhedron_87v_170f_zerodeg3_r12_finite_z_certified)<br>[SVG](figures/examples/polyhedron_87v_170f_zerodeg3_r12_finite_z_certified.svg) · [STL](models/polyhedron_87v_170f_zerodeg3_r12_finite_z_certified_1to1_100mm.stl)<br>[JSON](examples/champions/polyhedron_87v_170f_zerodeg3_r12_finite_z_certified.json) |
| **Tallest Sub-100 Closed Polyhedron** (2-cap lens, finite-Z) | **97** | **190** | **4** | $178.17^\circ$ | $H/D = 1/17{,}751$ (216b `iv`, 5/5 cases) | — | <a href="figures/examples/polyhedron_97v_190f_zerodeg3_r8_finite_z_certified.svg"><img src="figures/examples/polyhedron_97v_190f_zerodeg3_r8_finite_z_certified.svg" width="220" alt="97-vertex lens"></a> | [3D viewer](https://edemaine.github.io/ununfoldable-convex/viewer/?model=polyhedron_97v_190f_zerodeg3_r8_finite_z_certified)<br>[SVG](figures/examples/polyhedron_97v_190f_zerodeg3_r8_finite_z_certified.svg) · [STL](models/polyhedron_97v_190f_zerodeg3_r8_1to1_100mm.stl)<br>[JSON](examples/champions/polyhedron_97v_190f_zerodeg3_r8_finite_z_certified.json) |
| **Smallest Regular Tetrahedron** (4 × 28-vertex caps, finite-Z) | **104** | **204** | **4** | $179.89^\circ$ | $Z_{\max}/D = 4.90 \times 10^{-10}$ (266b `iv`) | [✓](lean/Durer/Champions/Tet104Asymptotic.lean)<br>$s \to 0^+$ | <a href="figures/examples/polyhedron_104v_204f_regtet_zerodeg3_r12_finite_z_certified.svg"><img src="figures/examples/polyhedron_104v_204f_regtet_zerodeg3_r12_finite_z_certified.svg" width="220" alt="104-vertex tetrahedron"></a> | [3D viewer](https://edemaine.github.io/ununfoldable-convex/viewer/?model=polyhedron_104v_204f_regtet_zerodeg3_r12_finite_z_certified)<br>[SVG](figures/examples/polyhedron_104v_204f_regtet_zerodeg3_r12_finite_z_certified.svg) · [STL](models/polyhedron_104v_204f_regtet_zerodeg3_r12_finite_z_certified_1to1_100mm.stl)<br>[JSON](examples/champions/polyhedron_104v_204f_regtet_zerodeg3_r12_finite_z_certified.json) |
| **Tallest Macroscopic 3D Dome** (under 200 vertices, finite-Z, 0 fans) | **196** | **388** | **4** | $179.97^\circ$ | $Z_{\max}/D = 0.2360 = 1/4.24$ ($2.174\times$ flat-tet vol, $\Theta_{\text{cap}} = 41.0^\circ$) | [✓](lean/Durer/Champions/Tet196SuperDome.lean)<br>$s = 1$ | <a href="figures/examples/polyhedron_196v_ns7_r12_sub200_zm2360_certified.svg"><img src="figures/examples/polyhedron_196v_ns7_r12_sub200_zm2360_certified.svg" width="220" alt="196-vertex super-dome"></a> | [3D viewer](https://edemaine.github.io/ununfoldable-convex/viewer/?model=polyhedron_196v_ns7_r12_sub200_zm2360_certified)<br>[SVG](figures/examples/polyhedron_196v_ns7_r12_sub200_zm2360_certified.svg) · [STL](models/polyhedron_196v_ns7_r12_sub200_zm2360_1to1_100mm.stl)<br>[JSON](examples/champions/polyhedron_196v_ns7_r12_sub200_zm2360_certified.json) |
| **Smallest Macroscopic Zero-Splitter Tet** (finite-Z, 0 fans) | **208** | **412** | **4** | $179.52^\circ$ | $Z_{\max}/D = 1/12.5$ ($1.485\times$ vol, $d/D = 1/415$) | — | <a href="figures/examples/polyhedron_208v_412f_r11_54v_nosplitter_zm08_certified.svg"><img src="figures/examples/polyhedron_208v_412f_r11_54v_nosplitter_zm08_certified.svg" width="220" alt="208-vertex tetrahedron"></a> | [3D viewer](https://edemaine.github.io/ununfoldable-convex/viewer/?model=polyhedron_208v_412f_r11_54v_nosplitter_zm08_certified)<br>[SVG](figures/examples/polyhedron_208v_412f_r11_54v_nosplitter_zm08_certified.svg) · [STL](models/polyhedron_208v_r11_54v_nosplitter_zm08_1to1_100mm.stl)<br>[JSON](examples/champions/polyhedron_208v_412f_r11_54v_nosplitter_zm08_certified.json) |
| **Largest Min Dihedral Bend (Most Tactile)** (finite-Z, 0 fans) | 220 | 436 | **4** | $175.32^\circ$ | $\delta_{\min} = 2.80 \times 10^{-3\circ}$, $\kappa = 10^{6.36}$, $Z/D = 1/11.1$ | — | <a href="figures/examples/polyhedron_220v_436f_r11_ns8_tactile_zm09_certified.svg"><img src="figures/examples/polyhedron_220v_436f_r11_ns8_tactile_zm09_certified.svg" width="220" alt="220-vertex tactile tetrahedron"></a> | [3D viewer](https://edemaine.github.io/ununfoldable-convex/viewer/?model=polyhedron_220v_436f_r11_ns8_tactile_zm09_certified)<br>[SVG](figures/examples/polyhedron_220v_436f_r11_ns8_tactile_zm09_certified.svg) · [STL](models/polyhedron_220v_r11_ns8_tactile_zm09_1to1_100mm.stl)<br>[JSON](examples/champions/polyhedron_220v_436f_r11_ns8_tactile_zm09_certified.json) |
| **Lowest Finite-Z Curvature Ratio** (pure edge-only, 0 fans) | 220 | 436 | **4** | $176.05^\circ$ | $\kappa = 10^{6.19}$, $\delta_{\min} = 1.82 \times 10^{-3\circ}$, $Z/D = 1/20.0$ | [✓](lean/Durer/Champions/Tet220PureEdge.lean)<br>$s = 1$ | <a href="figures/examples/polyhedron_220v_436f_r11_ns8_lowkappa_zm05_certified.svg"><img src="figures/examples/polyhedron_220v_436f_r11_ns8_lowkappa_zm05_certified.svg" width="220" alt="220-vertex low-kappa tetrahedron"></a> | [3D viewer](https://edemaine.github.io/ununfoldable-convex/viewer/?model=polyhedron_220v_436f_r11_ns8_lowkappa_zm05_certified)<br>[SVG](figures/examples/polyhedron_220v_436f_r11_ns8_lowkappa_zm05_certified.svg) · [STL](models/polyhedron_220v_r11_ns8_lowkappa_zm05_1to1_100mm.stl)<br>[JSON](examples/champions/polyhedron_220v_436f_r11_ns8_lowkappa_zm05_certified.json) |
| **Largest 3D Feature Size Overall** (`TwinPeak7`, finite-Z, 0 fans) | 220 | 436 | 3 | $177.34^\circ$ | $f_{\min}/D = 1/124$, $d/D = 1/84.3$, $Z/D = 1/66.7$ ($1.08\times$ vol) | [✓](lean/Durer/Champions/Tet220TwinPeak.lean)<br>$s = 1$ | <a href="figures/examples/polyhedron_220v_436f_r15_tp7_maxfmin_zm015_certified.svg"><img src="figures/examples/polyhedron_220v_436f_r15_tp7_maxfmin_zm015_certified.svg" width="220" alt="220-vertex largest feature-size TwinPeak7 tetrahedron"></a> | [3D viewer](https://edemaine.github.io/ununfoldable-convex/viewer/?model=polyhedron_220v_436f_r15_tp7_maxfmin_zm015_certified)<br>[SVG](figures/examples/polyhedron_220v_436f_r15_tp7_maxfmin_zm015_certified.svg) · [STL](models/polyhedron_220v_r15_tp7_maxfmin_zm015_1to1_100mm.stl)<br>[JSON](examples/champions/polyhedron_220v_436f_r15_tp7_maxfmin_zm015_certified.json) |
| **Domed 1/20-Height High-Feature-Size Tet** (`TwinPeak7`, all $\theta > 1^\circ$) | 220 | 436 | 3 | $177.98^\circ$ | $f_{\min}/D = 1/135$, $d/D = 1/83.5$, $Z/D = 1/20.0$ ($1.25\times$ vol, $\theta_{\min} = 1.01^\circ$) | — | <a href="figures/examples/polyhedron_220v_436f_r15_tp7_domed_zm050_certified.svg"><img src="figures/examples/polyhedron_220v_436f_r15_tp7_domed_zm050_certified.svg" width="220" alt="220-vertex domed TwinPeak7 tetrahedron"></a> | [3D viewer](https://edemaine.github.io/ununfoldable-convex/viewer/?model=polyhedron_220v_436f_r15_tp7_domed_zm050_certified)<br>[SVG](figures/examples/polyhedron_220v_436f_r15_tp7_domed_zm050_certified.svg) · [STL](models/polyhedron_220v_r15_tp7_domed_zm050_1to1_100mm.stl)<br>[JSON](examples/champions/polyhedron_220v_436f_r15_tp7_domed_zm050_certified.json) |
| **Exact-Isosceles `Barish7` 1/20-Height Dome** (finite-Z, 0 fans) | 220 | 436 | 3 | $178.80^\circ$ | $f_{\min}/D = 1/388$, $d/D = 1/114$, $Z/D = 1/20.0$ ($1.25\times$ vol) | — | <a href="figures/examples/polyhedron_220v_436f_r14_t3_maxfmin_zm050_certified.svg"><img src="figures/examples/polyhedron_220v_436f_r14_t3_maxfmin_zm050_certified.svg" width="220" alt="220-vertex Barish7 feature-size tetrahedron"></a> | [3D viewer](https://edemaine.github.io/ununfoldable-convex/viewer/?model=polyhedron_220v_436f_r14_t3_maxfmin_zm050_certified)<br>[SVG](figures/examples/polyhedron_220v_436f_r14_t3_maxfmin_zm050_certified.svg) · [STL](models/polyhedron_220v_r14_t3_maxfmin_zm050_1to1_100mm.stl)<br>[JSON](examples/champions/polyhedron_220v_436f_r14_t3_maxfmin_zm050_certified.json) |
| **Largest 3D Vertex Separation & Domed Feature Size** (finite-Z, 0 fans) | 220 | 436 | 3 | $177.99^\circ$ | $d/D = 1/78.0$, $f_{\min}/D = 1/455$, $Z/D = 1/12.5$ ($1.41\times$ vol) | — | <a href="figures/examples/polyhedron_220v_436f_r14_t3_domed_zm080_certified.svg"><img src="figures/examples/polyhedron_220v_436f_r14_t3_domed_zm080_certified.svg" width="220" alt="220-vertex domed vertex-separation tetrahedron"></a> | [3D viewer](https://edemaine.github.io/ununfoldable-convex/viewer/?model=polyhedron_220v_436f_r14_t3_domed_zm080_certified)<br>[SVG](figures/examples/polyhedron_220v_436f_r14_t3_domed_zm080_certified.svg) · [STL](models/polyhedron_220v_r14_t3_domed_zm080_1to1_100mm.stl)<br>[JSON](examples/champions/polyhedron_220v_436f_r14_t3_domed_zm080_certified.json) |
| **1/10-Height High-Feature-Size Dome** (finite-Z, 0 fans) | 220 | 436 | 3 | $178.15^\circ$ | $Z/D = 1/10.0$ ($1.52\times$ vol), $f_{\min}/D = 1/528$, $d/D = 1/102$ | — | <a href="figures/examples/polyhedron_220v_436f_r14_t3_domed_zm100_certified.svg"><img src="figures/examples/polyhedron_220v_436f_r14_t3_domed_zm100_certified.svg" width="220" alt="220-vertex 1/10 dome tetrahedron"></a> | [3D viewer](https://edemaine.github.io/ununfoldable-convex/viewer/?model=polyhedron_220v_436f_r14_t3_domed_zm100_certified)<br>[SVG](figures/examples/polyhedron_220v_436f_r14_t3_domed_zm100_certified.svg) · [STL](models/polyhedron_220v_r14_t3_domed_zm100_1to1_100mm.stl)<br>[JSON](examples/champions/polyhedron_220v_436f_r14_t3_domed_zm100_certified.json) |
| **Largest 3D Feature Size & Separation (Zero-Deg-3)** (finite-Z, 0 fans) | 220 | 436 | **4** | $178.34^\circ$ | $f_{\min}/D = 1/1{,}467$, $d/D = 1/229$, $Z/D = 1/25.0$ | [✓](lean/Durer/Champions/Tet220MaxFeature.lean)<br>$s = 1$ | <a href="figures/examples/polyhedron_220v_436f_r13_ns8_maxfmin_zm040_certified.svg"><img src="figures/examples/polyhedron_220v_436f_r13_ns8_maxfmin_zm040_certified.svg" width="220" alt="220-vertex zero-deg-3 feature-size tetrahedron"></a> | [3D viewer](https://edemaine.github.io/ununfoldable-convex/viewer/?model=polyhedron_220v_436f_r13_ns8_maxfmin_zm040_certified)<br>[SVG](figures/examples/polyhedron_220v_436f_r13_ns8_maxfmin_zm040_certified.svg) · [STL](models/polyhedron_220v_r13_ns8_maxfmin_zm040_1to1_100mm.stl)<br>[JSON](examples/champions/polyhedron_220v_436f_r13_ns8_maxfmin_zm040_certified.json) |
| **Largest Min Face Angle in Macroscopic 3D** (finite-Z, 0 fans) | 220 | 436 | 3 | $174.83^\circ$ | $\theta_{\min} = 2.17^\circ$, $Z/D = 1/13.5$, $d/D = 1/425$ | — | <a href="figures/examples/polyhedron_220v_436f_f8_r9_physical_certified.svg"><img src="figures/examples/polyhedron_220v_436f_f8_r9_physical_certified.svg" width="220" alt="220-vertex min-angle tetrahedron"></a> | [3D viewer](https://edemaine.github.io/ununfoldable-convex/viewer/?model=polyhedron_220v_436f_f8_r9_physical_certified)<br>[SVG](figures/examples/polyhedron_220v_436f_f8_r9_physical_certified.svg) · [STL](models/polyhedron_220v_f8_r9_physical_1to1_100mm.stl)<br>[JSON](examples/champions/polyhedron_220v_436f_f8_r9_physical_certified.json) |
| **Lowest Max Face Angle (Macroscopic Finite-Z)** | 364 | 724 | **4** | $164.59^\circ$ | $Z_{\max}/D = 1/51.7$, $d/D = 1/1{,}803$ | — | <a href="figures/examples/polyhedron_flagship2_93v_364v_sub165_certified.svg"><img src="figures/examples/polyhedron_flagship2_93v_364v_sub165_certified.svg" width="220" alt="364-vertex sub-165 tetrahedron"></a> | [3D viewer](https://edemaine.github.io/ununfoldable-convex/viewer/?model=polyhedron_flagship2_93v_364v_sub165_certified)<br>[SVG](figures/examples/polyhedron_flagship2_93v_364v_sub165_certified.svg) · [STL](models/polyhedron_flagship2_93v_364v_sub165_truescale_1to1.stl)<br>[JSON](examples/champions/polyhedron_flagship2_93v_364v_sub165_certified.json) |
| **Lowest Max Face Angle Overall** ($4\times\text{SNSF-Q86}$) | 2,116 | 4,228 | **4** | $151.85^\circ$ | Within $1.85^\circ$ of proved $150^\circ$ barrier (8.93M half-spaces) | [✓](lean/Durer/Champions/Tet2116LowAngle.lean)<br>$s \to 0^+$ | <a href="figures/examples/polyhedron_2116v_4228f_regtet_snsfq86_k16d6_151deg.svg"><img src="figures/examples/polyhedron_2116v_4228f_regtet_snsfq86_k16d6_151deg.svg" width="220" alt="2,116-vertex tetrahedron"></a> | [3D viewer](https://edemaine.github.io/ununfoldable-convex/viewer/?model=polyhedron_2116v_4228f_regtet_snsfq86_k16d6_151deg)<br>[SVG](figures/examples/polyhedron_2116v_4228f_regtet_snsfq86_k16d6_151deg.svg)<br>[JSON](examples/champions/polyhedron_2116v_4228f_regtet_snsfq86_k16d6_151deg.json) |
| *Related work: Shiota & Kamata (2026)* (asymmetric tet, non-triangulated; also 136-tri proof draft) | **70** | **88** (136 tri) | 3 | — | $s = 2^{-528}$; whole-solid ZDD proof (107,706 paths, 4096b `iv`); uses our 28v & 8v caps | — | — | [Repo](https://github.com/ShiotaTakumi/ConvexUnunfoldablePolyhedra)<br>[Zenodo v1.0.0](https://doi.org/10.5281/zenodo.25008386) |
| *Baseline: Barish (2026)* | 276 | 548 | 3 | $180.00^\circ$ | $d/D = 1.5 \times 10^{-35}$, $s = 2^{-32768}$ | [✓](https://github.com/RBarish-UTokyo/Durer-Counterexample-Lean4)<br>$s = 2^{-32768}$ | <a href="figures/examples/r0_barish_71v_3rim.svg"><img src="figures/examples/r0_barish_71v_3rim.svg" width="220" alt="Barish 71-vertex cap"></a> | [3D viewer](https://edemaine.github.io/ununfoldable-convex/viewer/?model=r0_barish_71v_3rim)<br>[SVG](figures/examples/r0_barish_71v_3rim.svg)<br>[JSON](examples/history/r0_barish_71v_3rim.json) |

### Strictly Convex Caps

| Record Category | $V$ ($n_{\text{rim}}$) | $F$ | $\min d_{\text{int}}$ | $\theta_{\min}$ | $\theta_{\max}$ | $f_{\min}/D$ | $d_{\min}/D$ | Lean 4 | Figure | Files |
| :--- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | :---: | :---: | :--- |
| **Smallest 3-Rim Cap (Zero-Deg-3)** *(proved sharp)* | **28** (3) | **51** | **4** | $0.000^\circ$ | $179.81^\circ$ | $4.2 \times 10^{-42}$ | $2.8 \times 10^{-41}$ | [✓](lean/Durer/Champions/Tet104Asymptotic.lean) | <a href="figures/examples/cap_28v_3rim_zerodeg3.svg"><img src="figures/examples/cap_28v_3rim_zerodeg3.svg" width="200" alt="28-vertex zero-deg-3 cap"></a> | [3D viewer](https://edemaine.github.io/ununfoldable-convex/viewer/?model=cap_28v_3rim_zerodeg3)<br>[SVG](figures/examples/cap_28v_3rim_zerodeg3.svg)<br>[JSON](examples/champions/cap_28v_3rim_zerodeg3.json) |
| **Smallest Purely Stacked 3-Rim Cap** | **28** (3) | **51** | 3 | $0.000^\circ$ | $179.99^\circ$ | $3.5 \times 10^{-37}$ | $2.2 \times 10^{-33}$ | — | <a href="figures/examples/cap_28v_3rim_stacked.svg"><img src="figures/examples/cap_28v_3rim_stacked.svg" width="200" alt="28-vertex stacked cap"></a> | [3D viewer](https://edemaine.github.io/ununfoldable-convex/viewer/?model=cap_28v_3rim_stacked)<br>[SVG](figures/examples/cap_28v_3rim_stacked.svg)<br>[JSON](examples/champions/cap_28v_3rim_stacked.json) |
| **Tallest Macroscopic Finite-Z Cap** ($Z_{\max}/D = 1/4.24$) | **51** (3) | **97** | **4** | $0.004^\circ$ | $179.97^\circ$ | $6.1 \times 10^{-8}$ | $1/4{,}935$ | [✓](lean/Durer/Champions/Tet196SuperDome.lean)<br>$s = 1$ | <a href="figures/examples/cap_51v_ns7_r12_sub200_zm2360_certified.svg"><img src="figures/examples/cap_51v_ns7_r12_sub200_zm2360_certified.svg" width="200" alt="51-vertex super-dome cap"></a> | [3D viewer](https://edemaine.github.io/ununfoldable-convex/viewer/?model=cap_51v_ns7_r12_sub200_zm2360_certified)<br>[SVG](figures/examples/cap_51v_ns7_r12_sub200_zm2360_certified.svg) · [STL](models/cap_51v_ns7_r12_sub200_zm2360_1to1_100mm.stl)<br>[JSON](examples/champions/cap_51v_ns7_r12_sub200_zm2360_certified.json) |
| **Smallest Zero-Splitter Cap (Zero-Deg-3)** | **54** (3) | **103** | **4** | $0.264^\circ$ | $179.45^\circ$ | $1/74{,}059$ | $1/396$ | — | <a href="figures/examples/cap_54v_3rim_nosplitter_ns8_spread.svg"><img src="figures/examples/cap_54v_3rim_nosplitter_ns8_spread.svg" width="200" alt="54-vertex zero-splitter cap"></a> | [3D viewer](https://edemaine.github.io/ununfoldable-convex/viewer/?model=cap_54v_3rim_nosplitter_ns8_spread)<br>[SVG](figures/examples/cap_54v_3rim_nosplitter_ns8_spread.svg)<br>[JSON](examples/champions/cap_54v_3rim_nosplitter_ns8_spread.json) |
| **Smallest Zero-Splitter Cap (6-Rim)** | **51** (6) | **94** | 3 | $0.055^\circ$ | $179.42^\circ$ | $1/92{,}954$ | $1/483$ | — | <a href="figures/examples/cap_51v_6rim_nosplitter_barish7.svg"><img src="figures/examples/cap_51v_6rim_nosplitter_barish7.svg" width="200" alt="51-vertex 6-rim cap"></a> | [3D viewer](https://edemaine.github.io/ununfoldable-convex/viewer/?model=cap_51v_6rim_nosplitter_barish7)<br>[SVG](figures/examples/cap_51v_6rim_nosplitter_barish7.svg)<br>[JSON](examples/champions/cap_51v_6rim_nosplitter_barish7.json) |
| **Largest Feature Size & Separation Cap Overall** (12-rim `TwinPeak7`) | 57 (12) | 100 | 3 | $2.039^\circ$ | $172.76^\circ$ | **$1/70.9$** | **$1/46.6$** | [✓](lean/Durer/Champions/Cap57TwinPeak.lean) | <a href="figures/examples/cap_57v_12rim_tp7_max_feature.svg"><img src="figures/examples/cap_57v_12rim_tp7_max_feature.svg" width="200" alt="57-vertex 12-rim TwinPeak7 max feature-size cap"></a> | [3D viewer](https://edemaine.github.io/ununfoldable-convex/viewer/?model=cap_57v_12rim_tp7_max_feature)<br>[SVG](figures/examples/cap_57v_12rim_tp7_max_feature.svg)<br>[JSON](examples/champions/cap_57v_12rim_tp7_max_feature.json) |
| **12-Rim Exact-Isosceles `Barish7` Cap** *(prior record)* | 57 (12) | 100 | 3 | $0.761^\circ$ | $177.34^\circ$ | $1/209$ | $1/83.0$ | — | <a href="figures/examples/cap_57v_12rim_barish7_max_feature.svg"><img src="figures/examples/cap_57v_12rim_barish7_max_feature.svg" width="200" alt="57-vertex 12-rim Barish7 max feature-size cap"></a> | [3D viewer](https://edemaine.github.io/ununfoldable-convex/viewer/?model=cap_57v_12rim_barish7_max_feature)<br>[SVG](figures/examples/cap_57v_12rim_barish7_max_feature.svg)<br>[JSON](examples/champions/cap_57v_12rim_barish7_max_feature.json) |
| **Largest Feature Size 6-Rim Flat-Rim Cap** (`Barish7`) | 57 (6) | 106 | 3 | $0.608^\circ$ | $177.22^\circ$ | $1/357$ | $1/168$ | — | <a href="figures/examples/cap_57v_6rim_barish7_flatrim_max_feature.svg"><img src="figures/examples/cap_57v_6rim_barish7_flatrim_max_feature.svg" width="200" alt="57-vertex 6-rim flat-rim feature-size cap"></a> | [3D viewer](https://edemaine.github.io/ununfoldable-convex/viewer/?model=cap_57v_6rim_barish7_flatrim_max_feature)<br>[SVG](figures/examples/cap_57v_6rim_barish7_flatrim_max_feature.svg)<br>[JSON](examples/champions/cap_57v_6rim_barish7_flatrim_max_feature.json) |
| **Largest Feature Size 3-Rim Flat-Rim Cap** (`TwinPeak7`) | 57 (3) | 109 | 3 | $0.915^\circ$ | $177.34^\circ$ | **$1/123$** | $1/85.5$ | [✓](lean/Durer/Champions/Cap57TwinPeak.lean) | <a href="figures/examples/cap_57v_3rim_tp7_flatrim_max_feature.svg"><img src="figures/examples/cap_57v_3rim_tp7_flatrim_max_feature.svg" width="200" alt="57-vertex 3-rim flat-rim TwinPeak7 feature-size cap"></a> | [3D viewer](https://edemaine.github.io/ununfoldable-convex/viewer/?model=cap_57v_3rim_tp7_flatrim_max_feature)<br>[SVG](figures/examples/cap_57v_3rim_tp7_flatrim_max_feature.svg)<br>[JSON](examples/champions/cap_57v_3rim_tp7_flatrim_max_feature.json) |
| **3-Rim Flat-Rim Exact-Isosceles `Barish7` Cap** *(prior record)* | 57 (3) | 109 | 3 | $0.459^\circ$ | $179.08^\circ$ | $1/369$ | $1/144$ | — | <a href="figures/examples/cap_57v_3rim_barish7_flatrim_max_feature.svg"><img src="figures/examples/cap_57v_3rim_barish7_flatrim_max_feature.svg" width="200" alt="57-vertex 3-rim flat-rim Barish7 feature-size cap"></a> | [3D viewer](https://edemaine.github.io/ununfoldable-convex/viewer/?model=cap_57v_3rim_barish7_flatrim_max_feature)<br>[SVG](figures/examples/cap_57v_3rim_barish7_flatrim_max_feature.svg)<br>[JSON](examples/champions/cap_57v_3rim_barish7_flatrim_max_feature.json) |
| **Largest Feature Size Zero-Deg-3 Cap** (6-rim) | 57 (6) | 106 | **4** | $0.161^\circ$ | $179.51^\circ$ | $1/916$ | $1/167$ | — | <a href="figures/examples/cap_57v_6rim_ns8_zerodeg3_max_feature.svg"><img src="figures/examples/cap_57v_6rim_ns8_zerodeg3_max_feature.svg" width="200" alt="57-vertex 6-rim zero-deg-3 feature-size cap"></a> | [3D viewer](https://edemaine.github.io/ununfoldable-convex/viewer/?model=cap_57v_6rim_ns8_zerodeg3_max_feature)<br>[SVG](figures/examples/cap_57v_6rim_ns8_zerodeg3_max_feature.svg)<br>[JSON](examples/champions/cap_57v_6rim_ns8_zerodeg3_max_feature.json) |
| **Largest Vertex Separation 6-Rim Cap** (Lean 4) | 57 (6) | 106 | 3 | $0.957^\circ$ | $177.67^\circ$ | $1/2{,}483$ | $1/60.5$ | [✓](lean/Durer/Champions/Cap57Spread.lean) | <a href="figures/examples/cap_57v_6rim_s8_ultra_spread.svg"><img src="figures/examples/cap_57v_6rim_s8_ultra_spread.svg" width="200" alt="57-vertex 6-rim ultra-spread cap"></a> | [3D viewer](https://edemaine.github.io/ununfoldable-convex/viewer/?model=cap_57v_6rim_s8_ultra_spread)<br>[SVG](figures/examples/cap_57v_6rim_s8_ultra_spread.svg)<br>[JSON](examples/champions/cap_57v_6rim_s8_ultra_spread.json) |
| **Largest Vertex Separation Zero-Deg-3 Cap** (6-rim, int 2D) | 57 (6) | 106 | **4** | $0.329^\circ$ | $179.12^\circ$ | $1/3{,}377$ | $1/75.4$ | — | <a href="figures/examples/cap_57v_6rim_ns8_zerodeg3_spread.svg"><img src="figures/examples/cap_57v_6rim_ns8_zerodeg3_spread.svg" width="200" alt="57-vertex 6-rim zero-deg-3 cap"></a> | [3D viewer](https://edemaine.github.io/ununfoldable-convex/viewer/?model=cap_57v_6rim_ns8_zerodeg3_spread)<br>[SVG](figures/examples/cap_57v_6rim_ns8_zerodeg3_spread.svg)<br>[JSON](examples/champions/cap_57v_6rim_ns8_zerodeg3_spread.json) |
| **Largest Vertex Separation 3-Rim Flat-Rim Cap** (`TwinPeak7`) | 57 (3) | 109 | 3 | $0.971^\circ$ | $178.04^\circ$ | $1/127$ | **$1/83.5$** | — | <a href="figures/examples/cap_57v_3rim_tp7_flatrim_spread.svg"><img src="figures/examples/cap_57v_3rim_tp7_flatrim_spread.svg" width="200" alt="57-vertex 3-rim flat-rim TwinPeak7 spread cap"></a> | [3D viewer](https://edemaine.github.io/ununfoldable-convex/viewer/?model=cap_57v_3rim_tp7_flatrim_spread)<br>[SVG](figures/examples/cap_57v_3rim_tp7_flatrim_spread.svg)<br>[JSON](examples/champions/cap_57v_3rim_tp7_flatrim_spread.json) |
| **Largest Minimum Face Angle** (integer 2D) | 57 (3) | 109 | 3 | $2.532^\circ$ | $174.76^\circ$ | $1/10{,}632$ | $1/512$ | — | <a href="figures/examples/cap_57v_3rim_f8_max_thetamin.svg"><img src="figures/examples/cap_57v_3rim_f8_max_thetamin.svg" width="200" alt="57-vertex max-thetamin cap"></a> | [3D viewer](https://edemaine.github.io/ununfoldable-convex/viewer/?model=cap_57v_3rim_f8_max_thetamin)<br>[SVG](figures/examples/cap_57v_3rim_f8_max_thetamin.svg)<br>[JSON](examples/champions/cap_57v_3rim_f8_max_thetamin.json) |
| **Smallest 3-Digit Integer Grid** (3-rim $\le 500$ / 6-rim $\le 950$) | 57 (3/6) | 109/106 | 3 | $0.567^\circ$ | $178.09^\circ$ | $1/6{,}983$ · $1/50{,}000$ | $1/240$ · $1/77.6$ | — | <a href="figures/examples/cap_57v_3rim_drawable_3digit_int.svg"><img src="figures/examples/cap_57v_3rim_drawable_3digit_int.svg" width="200" alt="57-vertex 3-rim integer grid cap"></a><br><a href="figures/examples/cap_57v_6rim_drawable_3digit_int.svg"><img src="figures/examples/cap_57v_6rim_drawable_3digit_int.svg" width="200" alt="57-vertex 6-rim integer grid cap"></a> | 3-rim: [3D](https://edemaine.github.io/ununfoldable-convex/viewer/?model=cap_57v_3rim_drawable_3digit_int) · [SVG](figures/examples/cap_57v_3rim_drawable_3digit_int.svg) · [JSON](examples/champions/cap_57v_3rim_drawable_3digit_int.json)<br>6-rim: [3D](https://edemaine.github.io/ununfoldable-convex/viewer/?model=cap_57v_6rim_drawable_3digit_int) · [SVG](figures/examples/cap_57v_6rim_drawable_3digit_int.svg) · [JSON](examples/champions/cap_57v_6rim_drawable_3digit_int.json) |
| **Lowest Max Angle Multi-Rim Cap** (3-rim `SNSF-Q86` reaches $151.85^\circ$) | 480 (99) | 859 | **4** | $0.000^\circ$ | $151.95^\circ$ | $1.3 \times 10^{-31}$ | $6.9 \times 10^{-28}$ | — | <a href="figures/examples/cap_480v_99rim_6xmwf63_k15d6_151deg.svg"><img src="figures/examples/cap_480v_99rim_6xmwf63_k15d6_151deg.svg" width="200" alt="480-vertex multi-rim cap"></a> | [3D viewer](https://edemaine.github.io/ununfoldable-convex/viewer/?model=cap_480v_99rim_6xmwf63_k15d6_151deg)<br>[SVG](figures/examples/cap_480v_99rim_6xmwf63_k15d6_151deg.svg)<br>[JSON](examples/champions/cap_480v_99rim_6xmwf63_k15d6_151deg.json) |
| *Baseline: Barish (2026) 3-Rim Cap* | 71 (3) | 137 | 3 | $0.000^\circ$ | $180.00^\circ$ | $3.9 \times 10^{-51}$ | $1.5 \times 10^{-35}$ | [✓](https://github.com/RBarish-UTokyo/Durer-Counterexample-Lean4) | <a href="figures/examples/r0_barish_71v_3rim.svg"><img src="figures/examples/r0_barish_71v_3rim.svg" width="200" alt="Barish 71-vertex cap"></a> | [3D viewer](https://edemaine.github.io/ununfoldable-convex/viewer/?model=r0_barish_71v_3rim)<br>[SVG](figures/examples/r0_barish_71v_3rim.svg)<br>[JSON](examples/history/r0_barish_71v_3rim.json) |

### Abstract Curvature Benchmarks (Non-Lifted)

The four benchmarks below use **abstract positive curvature weights** $\kappa_z > 0$ rather than curvatures induced by a 3D convex cap lifting $Z$ (so they are not 3D polyhedral caps, though the 55-vertex clamshell triangulation admits a flat-rim convex lift). See [`docs/PROGRESSION.md`](docs/PROGRESSION.md) for the proved geometric obstruction theorems explaining why lifted convex caps cannot cross the $150^\circ$ barrier via these local routes.

| Benchmark Category | $V$ ($n_{\text{rim}}$) | $F$ | $\min d_{\text{int}}$ | $\theta_{\min}$ | $\theta_{\max}$ | $d_{\min}/D$ | Figure | Files |
| :--- | ---: | ---: | ---: | ---: | ---: | ---: | :---: | :--- |
| **Smallest & Most Spread-Out Abstract Cap** | **22** (4) | **38** | **4** | $0.032^\circ$ | $179.61^\circ$ | $1/49.8$ | <a href="figures/examples/abstract_cap_22v_4rim_spread_deg4.svg"><img src="figures/examples/abstract_cap_22v_4rim_spread_deg4.svg" width="140" alt="22-vertex abstract cap"></a> | [Viewer](https://edemaine.github.io/ununfoldable-convex/viewer/?model=abstract_cap_22v_4rim_spread_deg4)<br>[SVG](figures/examples/abstract_cap_22v_4rim_spread_deg4.svg)<br>[JSON](examples/champions/abstract_cap_22v_4rim_spread_deg4.json) |
| **Blind-Discovered Pocket-Free 3-Rim Cap** | **42** (3) | **79** | **4** | $0.778^\circ$ | $174.92^\circ$ | $1/153$ | <a href="figures/examples/abstract_cap_42v_3rim_blind_deg4.svg"><img src="figures/examples/abstract_cap_42v_3rim_blind_deg4.svg" width="140" alt="42-vertex abstract cap"></a> | [Viewer](https://edemaine.github.io/ununfoldable-convex/viewer/?model=abstract_cap_42v_3rim_blind_deg4)<br>[SVG](figures/examples/abstract_cap_42v_3rim_blind_deg4.svg)<br>[JSON](examples/champions/abstract_cap_42v_3rim_blind_deg4.json) |
| **Clamshell Open-Spiral** (convex-liftable mesh) | 55 (4) | 104 | 3 | $1.008^\circ$ | $169.89^\circ$ | $1/550$ | <a href="figures/examples/abstract_cap_55v_4rim_clamshell_spiral.svg"><img src="figures/examples/abstract_cap_55v_4rim_clamshell_spiral.svg" width="140" alt="55-vertex clamshell abstract cap"></a> | [3D viewer](https://edemaine.github.io/ununfoldable-convex/viewer/?model=abstract_cap_55v_4rim_clamshell_spiral)<br>[SVG](figures/examples/abstract_cap_55v_4rim_clamshell_spiral.svg)<br>[JSON](examples/champions/abstract_cap_55v_4rim_clamshell_spiral.json) |
| **Lowest Max Angle Overall (Abstract)** | 63 (9) | 115 | **4** | $0.002^\circ$ | $140.25^\circ$ | $1.1 \times 10^{-9}$ | <a href="figures/examples/abstract_cap_63v_9rim_140deg.svg"><img src="figures/examples/abstract_cap_63v_9rim_140deg.svg" width="200" alt="63-vertex 140-degree abstract cap"></a> | [Viewer](https://edemaine.github.io/ununfoldable-convex/viewer/?model=abstract_cap_63v_9rim_140deg)<br>[SVG](figures/examples/abstract_cap_63v_9rim_140deg.svg)<br>[JSON](examples/champions/abstract_cap_63v_9rim_140deg.json) |

---

## Featured 1:1 True-Scale 3D-Printable & Paper-Craft Models

Watertight STL/OBJ meshes exported directly from the certified exact rational 3D coordinates $Q_i \in \mathbb{Q}^3$ with **zero exaggeration** in $x, y, z$ (scaled uniformly to a 100 mm edge), paired with raw hairline SVGs for laser-scoring. Additional models live in [`models/`](models/) (108 meshes and 21 hairline SVGs in total).

| Model | STL | OBJ | Hairline SVG | Geometry |
| :--- | :---: | :---: | :---: | :--- |
| **196-Vertex Super-Dome Tetrahedron** *(tallest)* | [`STL`](models/polyhedron_196v_ns7_r12_sub200_zm2360_1to1_100mm.stl) | [`OBJ`](models/polyhedron_196v_ns7_r12_sub200_zm2360_1to1_100mm.obj) | [`Cap SVG`](models/cap_51v_ns7_r12_sub200_zm2360_100mm_raw_hairline.svg) | $V=196, F=388, \min\deg=4$, $Z_{\max}/D = 1/4.24$ ($2.174\times$ vol) |
| **220-Vertex Largest Feature-Size Tetrahedron** (`TwinPeak7`) | [`STL`](models/polyhedron_220v_r15_tp7_maxfmin_zm015_1to1_100mm.stl) | [`OBJ`](models/polyhedron_220v_r15_tp7_maxfmin_zm015_1to1_100mm.obj) | [`Cap SVG`](models/cap_57v_r15_tp7_maxfmin_zm015_raw_hairline.svg) | $V=220, F=436, \min\deg=3$, $f_{\min}/D = 1/124$, $d/D = 1/84.3$, $Z/D = 1/66.7$ |
| **220-Vertex Domed 1/20-Height `TwinPeak7` Tetrahedron** | [`STL`](models/polyhedron_220v_r15_tp7_domed_zm050_1to1_100mm.stl) | [`OBJ`](models/polyhedron_220v_r15_tp7_domed_zm050_1to1_100mm.obj) | [`Cap SVG`](models/cap_57v_r15_tp7_domed_zm050_raw_hairline.svg) | $V=220, F=436, \min\deg=3$, $f_{\min}/D = 1/135$, $d/D = 1/83.5$, $Z/D = 1/20.0$, $\theta_{\min}=1.01^\circ$ |
| **220-Vertex Exact-Isosceles `Barish7` 1/20-Height Dome** | [`STL`](models/polyhedron_220v_r14_t3_maxfmin_zm050_1to1_100mm.stl) | [`OBJ`](models/polyhedron_220v_r14_t3_maxfmin_zm050_1to1_100mm.obj) | [`Cap SVG`](models/cap_57v_r14_t3_maxfmin_zm050_raw_hairline.svg) | $V=220, F=436, \min\deg=3$, $f_{\min}/D = 1/388$, $d/D = 1/114$, $Z/D = 1/20.0$ |
| **220-Vertex Domed Spread & Feature-Size Tetrahedron** | [`STL`](models/polyhedron_220v_r14_t3_domed_zm080_1to1_100mm.stl) | [`OBJ`](models/polyhedron_220v_r14_t3_domed_zm080_1to1_100mm.obj) | [`Cap SVG`](models/cap_57v_r14_t3_domed_zm080_raw_hairline.svg) | $V=220, F=436, \min\deg=3$, $d/D = 1/78.0$, $f_{\min}/D = 1/455$, $Z/D = 1/12.5$ |
| **220-Vertex 1/10-Height High-Feature-Size Dome** | [`STL`](models/polyhedron_220v_r14_t3_domed_zm100_1to1_100mm.stl) | [`OBJ`](models/polyhedron_220v_r14_t3_domed_zm100_1to1_100mm.obj) | [`Cap SVG`](models/cap_57v_r14_t3_domed_zm100_raw_hairline.svg) | $V=220, F=436, \min\deg=3$, $Z/D = 1/10.0$ ($1.52\times$ vol), $f_{\min}/D = 1/528$ |
| **220-Vertex Zero-Deg-3 Feature-Size Tetrahedron** | [`STL`](models/polyhedron_220v_r13_ns8_maxfmin_zm040_1to1_100mm.stl) | [`OBJ`](models/polyhedron_220v_r13_ns8_maxfmin_zm040_1to1_100mm.obj) | [`Cap SVG`](models/cap_57v_r13_ns8_maxfmin_zm040_raw_hairline.svg) | $V=220, F=436, \min\deg=4$, $f_{\min}/D = 1/1{,}467$, $d/D = 1/229$, $Z/D = 1/25.0$ |
| **220-Vertex Tactile-Dihedral Tetrahedron** (largest $\delta_{\min}$) | [`STL`](models/polyhedron_220v_r11_ns8_tactile_zm09_1to1_100mm.stl) | [`OBJ`](models/polyhedron_220v_r11_ns8_tactile_zm09_1to1_100mm.obj) | [`Cap SVG`](models/cap_57v_r11_ns8_tactile_zm09_raw_hairline.svg) | $V=220, F=436, \min\deg=4$, $\delta_{\min} = 2.80\times 10^{-3\circ}$, $Z/D = 1/11.1$ |
| **220-Vertex Lowest Curvature-Ratio Pure-Edge Tetrahedron** | [`STL`](models/polyhedron_220v_r11_ns8_lowkappa_zm05_1to1_100mm.stl) | [`OBJ`](models/polyhedron_220v_r11_ns8_lowkappa_zm05_1to1_100mm.obj) | [`Cap SVG`](models/cap_57v_r11_ns8_lowkappa_zm05_raw_hairline.svg) | $V=220, F=436, \min\deg=4$, $\kappa = 10^{6.19}$, $Z/D = 1/20.0$ |
| **208-Vertex Zero-Splitter Tetrahedron** | [`STL`](models/polyhedron_208v_r11_54v_nosplitter_zm08_1to1_100mm.stl) | [`OBJ`](models/polyhedron_208v_r11_54v_nosplitter_zm08_1to1_100mm.obj) | [`Cap SVG`](models/cap_54v_r11_54v_nosplitter_zm08_raw_hairline.svg) | $V=208, F=412, \min\deg=4$, $Z/D = 1/12.5$, $d/D = 1/415$ |
| **364-Vertex Sub-165° Finite-Height Tetrahedron** | [`STL`](models/polyhedron_flagship2_93v_364v_sub165_truescale_1to1.stl) | [`OBJ`](models/polyhedron_flagship2_93v_364v_sub165_truescale_1to1.obj) | — | $V=364, F=724, \min\deg=4$, $\theta_{\max} = 164.59^\circ$, $Z/D = 1/51.7$ |
| **104-Vertex Smallest Tetrahedron & 87-Vertex Smallest Lens** | [104-vertex](models/polyhedron_104v_204f_regtet_zerodeg3_r12_finite_z_certified_1to1_100mm.stl) · [87-vertex](models/polyhedron_87v_170f_zerodeg3_r12_finite_z_certified_1to1_100mm.stl) | [104-vertex](models/polyhedron_104v_204f_regtet_zerodeg3_r12_finite_z_certified_1to1_100mm.obj) · [87-vertex](models/polyhedron_87v_170f_zerodeg3_r12_finite_z_certified_1to1_100mm.obj) | — | $\min\deg=4$, finite-Z certified at $4.9\times 10^{-10}$ & $2.5\times 10^{-10}$ |

---

Additional per-example SVGs and round-by-round research figures live in [`figures/`](figures/) and are indexed in [`docs/PROGRESSION.md`](docs/PROGRESSION.md).

---

## Independent Verification

### 1. Quick Geometry & Convexity Audit (Python stdlib only)

Checks manifold topology, CCW orientation, exact `Fraction` strict convexity of caps and 3D strict half-space inequalities (including all 8.93M half-spaces of the 2,116-vertex record), positive Gaussian curvatures, exact feature size $f_{\min}/D$, and reproduces [`catalog.json`](catalog.json) across all 140 JSONs:

```bash
python verify/verify_all.py --quick
python verify/verify_all.py --quick --write-catalog catalog.json
```

### 2. Full Exact-`Fraction` Z3 Ununfoldability Proof (Python stdlib and `z3-solver`)

Proves via exact rational Z3 CEGAR that zero rim-rooted spanning cut forests survive first-order overlap witnesses:

```bash
pip install z3-solver
python verify/verify_all.py --full examples/champions/cap_28v_3rim_zerodeg3.json
python verify/verify_all.py --full examples/champions/cap_57v_6rim_s8_ultra_spread.json
```

### 3. Macroscopic Finite-Height `mpmath.iv` and Z3 Certification (`mpmath`, `numpy`, `z3-solver`)

Certifies strict 3D convexity, cap congruence, global outward-rounded interval-arithmetic Z3 UNSAT directly at finite 3D coordinates $Q_i \in \mathbb{Q}^3$, and independent high-precision exact 3D unfolding cross-checks:

```bash
pip install mpmath numpy z3-solver

# Tallest sub-200v Super-Dome (196v, Z/D = 1/4.24)
python verify/verify_r12_superdome.py examples/champions/polyhedron_196v_ns7_r12_sub200_zm2360_certified.json --dps 65

# Fewest-face (70v / 78f polygonal) & smallest zero-deg-3 (70v / 136f, 87v lens & 104v regular tet) champions
python verify/verify_r18_70v_78f.py examples/champions/polyhedron_70v_78f_r18_finite_z_certified.json
python verify/verify_r16_70v_zerodeg3.py examples/champions/polyhedron_70v_136f_zerodeg3_r16_finite_z_certified.json
python verify/audit_r12_finite_z_87_104.py examples/champions/polyhedron_104v_204f_regtet_zerodeg3_r12_finite_z_certified.json
python verify/audit_r12_finite_z_87_104.py examples/champions/polyhedron_87v_170f_zerodeg3_r12_finite_z_certified.json

# Feature-size, tactile-dihedral & lowest-kappa pure-edge champions (220v)
python verify/verify_r11_tactile.py examples/champions/polyhedron_220v_436f_r15_tp7_maxfmin_zm015_certified.json --dps 85
python verify/verify_r11_tactile.py examples/champions/polyhedron_220v_436f_r15_tp7_domed_zm050_certified.json --dps 100
python verify/verify_r11_tactile.py examples/champions/polyhedron_220v_436f_r14_t3_domed_zm080_certified.json
python verify/verify_r11_tactile.py examples/champions/polyhedron_220v_436f_r14_t3_domed_zm100_certified.json
python verify/verify_r11_tactile.py examples/champions/polyhedron_220v_436f_r13_ns8_maxfmin_zm040_certified.json
python verify/verify_r11_tactile.py examples/champions/polyhedron_220v_436f_r11_ns8_tactile_zm09_certified.json
python verify/verify_r11_tactile.py examples/champions/polyhedron_220v_436f_r11_ns8_lowkappa_zm05_certified.json

# Lowest-angle macroscopic finite-height champion (364v, 164.59 deg)
python verify/verify_onering_standalone.py examples/champions/polyhedron_flagship2_93v_364v_sub165_certified.json
```

### 4. Lean 4 Formal Verification (`lean/`)

All twelve flagship counterexamples—and all four conjecture refutations matching Barish's `Challenge.lean` definitions verbatim ([`lean/Durer/Defs.lean`](lean/Durer/Defs.lean), plus general polygonal polytope definitions in [`lean/Durer/PolygonalDefs.lean`](lean/Durer/PolygonalDefs.lean) and exact feature-size predicate `MinFeatureSizeGE` in [`lean/Durer/FeatureSize.lean`](lean/Durer/FeatureSize.lean))—are independently machine-verified in Lean 4.35.0 + Mathlib under [`lean/`](lean/) with **zero `sorry`**, **zero `admit`**, **zero `native_decide`**, and **only standard Lean axioms** (`[propext, Classical.choice, Quot.sound]`, transitively audited across all 16,918 declarations in [`lean/Audit.lean`](lean/Audit.lean)):

| Formalized Flagship | Module | Verified Properties |
| :--- | :--- | :--- |
| **70-Vertex, 78-Face Fewest-Faces Polyhedron** (non-triangulated 2-strong + 2-weak tet) | [`Tet70Faces78.lean`](lean/Durer/Champions/Tet70Faces78.lean) | $V=70, F=78$ (`28` tri, `42` quad, `8` pent; $E=146$), `IsRationalPolytope`, `IsConvexPolytope`, `Ival 200` weak paths + pure-RUP LRAT, `HasNoNet (facets S)`, `¬ GeneralDurerConjecture` |
| **70-Vertex Smallest Zero-Deg-3 Polyhedron** (2-strong + 2-weak tet) | [`Tet70ZeroDeg3.lean`](lean/Durer/Champions/Tet70ZeroDeg3.lean) | $V=70, F=136, \min\deg \ge 4$, `IsRationalPolytope`, 61 `Ival 160` weak paths + pure-RUP LRAT, `HasNoNet`, `¬ DurerConjecture` |
| **220-Vertex Overall Feature-Size `TwinPeak7` Tet** ($s = 1$, $Z/D = 1/67$) | [`Tet220TwinPeak.lean`](lean/Durer/Champions/Tet220TwinPeak.lean) | $V=220, F=436, \min\deg \ge 3$, literal $s=1$ (`256`-bit `Ival`), `MinFeatureSizeGE` ($> 1/124$), `MinEdgeRatioGE` ($> 1/85$), `HasNoNet`, `¬ DurerConjecture` |
| **57-Vertex `TwinPeak7` Feature-Size Caps** ($f_{\min}/D > 1/71$ & $1/123$) | [`Cap57TwinPeak.lean`](lean/Durer/Champions/Cap57TwinPeak.lean) | 58-vertex pyramids, 12-rim ($f/D > 1/71$, $d/D > 1/47$) & 3-rim flat-rim (`IsCap S e₃ 0`, $f/D > 1/123$, $d/D > 1/86$), `¬ FlatCapUniform`, `¬ FlatCapSqueeze` |
| **87-Vertex Smallest 2-Cap Lens Polyhedron** | [`Lens87ZeroDeg3.lean`](lean/Durer/Champions/Lens87ZeroDeg3.lean) | $V=87, F=170, \min\deg \ge 4$, `HasNoNet`, `¬ DurerConjecture`, `¬ StrongFlatDurer` |
| **104-Vertex Smallest Regular Tetrahedron** | [`Tet104Asymptotic.lean`](lean/Durer/Champions/Tet104Asymptotic.lean) | $V=104, F=204, \min\deg \ge 4$, `HasNoNet`, `¬ DurerConjecture`, `¬ StrongFlatDurer` |
| **196-Vertex Macroscopic Super-Dome** ($s = 1$, $Z/D = 1/4.24$) | [`Tet196SuperDome.lean`](lean/Durer/Champions/Tet196SuperDome.lean) | $V=196, F=388, \min\deg \ge 4$, literal $s=1$ coordinates, `HasNoNet`, `¬ DurerConjecture` |
| **220-Vertex Largest Feature-Size & Separation Tet** ($s = 1$, $Z/D = 1/25$) | [`Tet220MaxFeature.lean`](lean/Durer/Champions/Tet220MaxFeature.lean) | $V=220, F=436, \min\deg \ge 4$, literal $s=1$, `MinFeatureSizeGE` ($> 1/1{,}467$), `MinEdgeRatioGE` ($> 1/230$), `HasNoNet`, `¬ DurerConjecture` |
| **220-Vertex Macroscopic Pure-Edge Tetrahedron** ($s = 1$, $Z/D = 1/20$) | [`Tet220PureEdge.lean`](lean/Durer/Champions/Tet220PureEdge.lean) | $V=220, F=436, \min\deg \ge 4$, literal $s=1$ coordinates, `HasNoNet`, `¬ DurerConjecture` |
| **57-Vertex Maximum Feature-Size Caps** ($f_{\min}/D > 1/383$ & $1/615$) | [`Cap57Feature.lean`](lean/Durer/Champions/Cap57Feature.lean) | 58-vertex pyramids, literal `IsCap S e₃ 0`, `MinFeatureSizeGE`, `MinEdgeRatioGE`, `¬ FlatCapUniform`, `¬ FlatCapSqueeze` |
| **57-Vertex Ultra-Spread Caps** ($d_{\min}/D > 1/61$ & $1/102$) | [`Cap57Spread.lean`](lean/Durer/Champions/Cap57Spread.lean) | 58-vertex pyramids, literal `IsCap S e₃ 0`, `MinEdgeRatioGE`, `¬ FlatCapUniform`, `¬ FlatCapSqueeze` |
| **2,116-Vertex Lowest-Angle Tetrahedron** ($\theta_{\max} < 151.85^\circ$) | [`Tet2116LowAngle.lean`](lean/Durer/Champions/Tet2116LowAngle.lean) | $V=2{,}116, F=4{,}228, \min\deg \ge 4$, `MaxFaceAngleLT` ($< 151.85^\circ$), `HasNoNet`, `¬ DurerConjecture` |

All top-level theorems are collected in [`lean/Durer/ChallengeResults.lean`](lean/Durer/ChallengeResults.lean). To verify from scratch (configured with `--threads=1 --memory=3072` per Lean process in [`lean/lakefile.toml`](lean/lakefile.toml)):

```bash
cd lean
lake exe cache get
lake build Durer.ChallengeResults Audit
```

---

## Repository Layout

```text
.
├── README.md            # Summary of current best results and verification guide
├── LICENSE              # Apache License 2.0
├── catalog.json         # Auto-generated exact metrics for all 140 verified JSONs
├── docs/
│   └── PROGRESSION.md   # Full round-by-round chronicle (Rounds 0–18) & proved obstruction theorems
├── examples/
│   ├── champions/       # 82 current record holders (closed 3D, caps, abstract benchmarks)
│   └── history/         # 58 archived stepping stones from Rounds 0–12 (including Barish's 71-vertex baseline)
├── lean/                # Standalone Lean 4.35.0 + Mathlib formal proofs & axiom audit (12 flagships)
├── models/              # 108 watertight 1:1 STL/OBJ meshes & 21 raw hairline SVGs
├── figures/             # 51 per-example SVGs (examples/) & 64 round-by-round .png/.svg pairs
├── site/                # GitHub Pages static site builder (KaTeX) & interactive 3D viewer
└── verify/              # Standalone exact-Fraction, mpmath.iv, and Z3 verifiers
```

## License

Licensed under the [Apache License 2.0](LICENSE) (consistent with Lean 4, Mathlib, Barish's `Durer-Counterexample-Lean4`, and Shiota & Kamata's `ConvexUnunfoldablePolyhedra`).
