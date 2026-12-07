module

public import Durer.Defs
public import Durer.Polytope

public section

/-!
# Exact Feature-Size Metric (`MinFeatureSizeGE`) & Kernel Checker

Defines the exact 3D feature-size ratio predicate `MinFeatureSizeGE S ρ` for a triangulated
polyhedron `S ⊂ ℝ³`:
  `f_min / D ≥ ρ`, where `f_min = min_{v ∉ e} dist(v, segment(e))` over all vertices `v ∈ S`
  and all non-incident edges `e = {u, w}` of faces `T ∈ faces S`, and `D = max_{a, b ∈ S} dist(a, b)`.

Provides an `O(|E| · |V|)` exact-integer kernel checker `checkFeatureSizeSlice` with a 1D
axis-aligned bounding-box fast path (eliminating >99% of vertex-edge pairs with pure additions,
zero multiplications) and exact quadratic/Lagrange fallback, proving
`IntMesh.minFeatureSizeGE_of_checks` with zero `sorry` and only standard Lean axioms.
-/

namespace Durer

/-- Feature size of a triangulated polyhedron `S` is at least `ρ` times its diameter:
for every triangular face `T ∈ faces S`, every edge `{u, w} ⊆ T` (`u ≠ w`), every non-incident
vertex `v ∈ S` (`v ≠ u`, `v ≠ w`), every point `x ∈ segment ℝ u w` on the closed edge segment,
and every pair of vertices `a, b ∈ S`, we have `ρ * dist a b ≤ dist v x`. -/
@[expose] def MinFeatureSizeGE (S : Finset E3) (ρ : ℝ) : Prop :=
  ∀ T ∈ faces S, ∀ u ∈ T, ∀ w ∈ T, u ≠ w →
    ∀ v ∈ S, v ≠ u → v ≠ w →
      ∀ x ∈ segment ℝ u w, ∀ a ∈ S, ∀ b ∈ S,
        ρ * dist a b ≤ dist v x

/-! ## Exact-Integer Kernel Checkers -/

/-- Check `0 ≤ dMaxSq` and `distSqZ p q ≤ dMaxSq` for all `p, q ∈ verts`. -/
@[expose] def checkDiamSqLE (verts : List Vec3Z) (dMaxSq : ℤ) : Bool :=
  decide (0 ≤ dMaxSq) &&
  verts.all fun p => verts.all fun q => decide (distSqZ p q ≤ dMaxSq)

/-- Fast 1D separation test: returns `true` if `v` lies at distance `≥ thr` from `[min u w, max u w]`. -/
@[expose] def sep1D (v u w thr : ℤ) : Bool :=
  (decide (v + thr ≤ u) && decide (v + thr ≤ w)) ||
  (decide (u + thr ≤ v) && decide (w + thr ≤ v))

/-- Check that `lhsSq ≤ rhsMul * dist²(pv, segment(pu, pw))` in exact integers when
`pv ≠ pu` and `pv ≠ pw`, using a 1D bounding-box fast path with threshold `thr`
(`0 ≤ thr`, `lhsSq ≤ rhsMul * thr²`) and precomputed `d = pw - pu`, `lenSq = ‖d‖²`,
`lhsMulLen = lhsSq * lenSq`. -/
@[expose] def checkVertEdgeFeature (pv pu pw d : Vec3Z) (lenSq lhsSq lhsMulLen rhsMul thr : ℤ) : Bool :=
  if sep1D pv.1 pu.1 pw.1 thr || sep1D pv.2.1 pu.2.1 pw.2.1 thr || sep1D pv.2.2 pu.2.2 pw.2.2 thr then
    true
  else if (pv == pu) || (pv == pw) then
    true
  else
    let r := subZ pv pu
    let proj := dotZ r d
    if proj ≤ 0 then
      decide (lhsSq ≤ rhsMul * normSqZ r)
    else if lenSq ≤ proj then
      decide (lhsSq ≤ rhsMul * distSqZ pv pw)
    else
      decide (lhsMulLen ≤ rhsMul * normSqZ (crossZ r d))

/-- Check `checkVertEdgeFeature` for a single edge `(pu, pw)` against all `pv ∈ verts`,
precomputing `d`, `lenSq`, and `lhsSq * lenSq` once per edge. -/
@[expose] def checkEdgeFeatureAllVerts (verts : List Vec3Z) (pu pw : Vec3Z)
    (lhsSq rhsMul thr : ℤ) : Bool :=
  let d := subZ pw pu
  let lenSq := normSqZ d
  let lhsMulLen := lhsSq * lenSq
  verts.all fun pv => checkVertEdgeFeature pv pu pw d lenSq lhsSq lhsMulLen rhsMul thr

/-- Check `checkEdgeFeatureAllVerts` for every oriented edge `(i, j)` with `i < j` of every
triangle in `ts`, along with the threshold validity condition `0 ≤ thr ∧ lhsSq ≤ rhsMul * thr²`.
By `IntMesh.checkClosedManifold`, every undirected edge of the closed mesh appears as a directed
edge `(i, j)` with `i < j` in a unique triangle of `M.tris`. -/
@[expose] def checkFeatureSizeSlice (verts : List Vec3Z) (ts : List (ℕ × ℕ × ℕ))
    (dMaxSq ρ_num : ℤ) (ρ_den : ℕ) (thr : ℤ) : Bool :=
  let tree := BitTree.ofList verts
  let lhsSq := ρ_num * ρ_num * dMaxSq
  let rhsMul := (ρ_den : ℤ) * (ρ_den : ℤ)
  decide (0 ≤ thr) &&
  decide (lhsSq ≤ rhsMul * (thr * thr)) &&
  ts.all fun (a, b, c) =>
    let pa := tree.getD a (0, 0, 0)
    let pb := tree.getD b (0, 0, 0)
    let pc := tree.getD c (0, 0, 0)
    (if a < b then checkEdgeFeatureAllVerts verts pa pb lhsSq rhsMul thr else true) &&
    (if b < c then checkEdgeFeatureAllVerts verts pb pc lhsSq rhsMul thr else true) &&
    (if c < a then checkEdgeFeatureAllVerts verts pc pa lhsSq rhsMul thr else true)

/-! ## Soundness Lemmas -/

private lemma lagrange_normSqZ_crossZ (r d : Vec3Z) :
    normSqZ d * normSqZ r - dotZ r d * dotZ r d = normSqZ (crossZ r d) := by
  rcases r with ⟨r1, r2, r3⟩
  rcases d with ⟨d1, d2, d3⟩
  simp only [normSqZ, dotZ, crossZ]
  ring

private lemma sep1D_sq_le {v u w thr : ℤ} {b : ℝ} (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    (hthr : 0 ≤ thr) (hsep : sep1D v u w thr = true) :
    (thr : ℝ) ^ 2 ≤ ((v : ℝ) - ((1 - b) * (u : ℝ) + b * (w : ℝ))) ^ 2 := by
  have hthrR : (0 : ℝ) ≤ (thr : ℝ) := by exact_mod_cast hthr
  simp only [sep1D, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hsep
  rcases hsep with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have h1R : (v : ℝ) + (thr : ℝ) ≤ (u : ℝ) := by exact_mod_cast h1
    have h2R : (v : ℝ) + (thr : ℝ) ≤ (w : ℝ) := by exact_mod_cast h2
    have hdiff : (thr : ℝ) ≤ ((1 - b) * (u : ℝ) + b * (w : ℝ)) - (v : ℝ) := by nlinarith
    nlinarith
  · have h1R : (u : ℝ) + (thr : ℝ) ≤ (v : ℝ) := by exact_mod_cast h1
    have h2R : (w : ℝ) + (thr : ℝ) ≤ (v : ℝ) := by exact_mod_cast h2
    have hdiff : (thr : ℝ) ≤ (v : ℝ) - ((1 - b) * (u : ℝ) + b * (w : ℝ)) := by nlinarith
    nlinarith

private lemma dist_sq_toE3_ge_coord (M : IntMesh) (pv pu pw : Vec3Z) (b : ℝ) :
    ((M.scale : ℝ)⁻¹) ^ 2 * ((pv.1 : ℝ) - ((1 - b) * (pu.1 : ℝ) + b * (pw.1 : ℝ))) ^ 2 ≤
      (dist (M.toE3 pv) ((1 - b) • M.toE3 pu + b • M.toE3 pw)) ^ 2 ∧
    ((M.scale : ℝ)⁻¹) ^ 2 * ((pv.2.1 : ℝ) - ((1 - b) * (pu.2.1 : ℝ) + b * (pw.2.1 : ℝ))) ^ 2 ≤
      (dist (M.toE3 pv) ((1 - b) • M.toE3 pu + b • M.toE3 pw)) ^ 2 ∧
    ((M.scale : ℝ)⁻¹) ^ 2 * ((pv.2.2 : ℝ) - ((1 - b) * (pu.2.2 : ℝ) + b * (pw.2.2 : ℝ))) ^ 2 ≤
      (dist (M.toE3 pv) ((1 - b) • M.toE3 pu + b • M.toE3 pw)) ^ 2 := by
  have hnorm :
      (dist (M.toE3 pv) ((1 - b) • M.toE3 pu + b • M.toE3 pw)) ^ 2 =
        ((M.scale : ℝ)⁻¹) ^ 2 *
          (((pv.1 : ℝ) - ((1 - b) * (pu.1 : ℝ) + b * (pw.1 : ℝ))) ^ 2 +
           ((pv.2.1 : ℝ) - ((1 - b) * (pu.2.1 : ℝ) + b * (pw.2.1 : ℝ))) ^ 2 +
           ((pv.2.2 : ℝ) - ((1 - b) * (pu.2.2 : ℝ) + b * (pw.2.2 : ℝ))) ^ 2) := by
    rw [dist_eq_norm, norm_sq_E3]
    simp only [IntMesh.toE3, toE3Raw, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul, Fin.isValue]
    ring
  rw [hnorm]
  have hs : (0 : ℝ) ≤ ((M.scale : ℝ)⁻¹) ^ 2 := by positivity
  refine ⟨?_, ?_, ?_⟩ <;> nlinarith [
    sq_nonneg ((pv.1 : ℝ) - ((1 - b) * (pu.1 : ℝ) + b * (pw.1 : ℝ))),
    sq_nonneg ((pv.2.1 : ℝ) - ((1 - b) * (pu.2.1 : ℝ) + b * (pw.2.1 : ℝ))),
    sq_nonneg ((pv.2.2 : ℝ) - ((1 - b) * (pu.2.2 : ℝ) + b * (pw.2.2 : ℝ)))]

private lemma dist_sq_toE3_segment (M : IntMesh) (pv pu pw : Vec3Z) (t : ℝ) :
    (dist (M.toE3 pv) ((1 - t) • M.toE3 pu + t • M.toE3 pw)) ^ 2 =
      ((M.scale : ℝ)⁻¹) ^ 2 *
        ((normSqZ (subZ pv pu) : ℝ) - 2 * t * (dotZ (subZ pv pu) (subZ pw pu) : ℝ) +
          t ^ 2 * (normSqZ (subZ pw pu) : ℝ)) := by
  have hdiff :
      M.toE3 pv - ((1 - t) • M.toE3 pu + t • M.toE3 pw) =
        (M.scale : ℝ)⁻¹ • (toE3Raw (subZ pv pu) - t • toE3Raw (subZ pw pu)) := by
    unfold IntMesh.toE3
    rw [toE3Raw_sub, toE3Raw_sub, smul_sub, smul_sub, smul_sub, smul_sub]
    rw [smul_comm (M.scale : ℝ)⁻¹ t, smul_comm (M.scale : ℝ)⁻¹ t, sub_smul, one_smul]
    abel
  rw [dist_eq_norm, hdiff, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr (le_of_lt M.scale_pos_real)), mul_pow]
  congr 1
  rw [norm_sub_sq_real, norm_sq_toE3Raw, real_inner_smul_right, inner_toE3Raw,
    norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, norm_sq_toE3Raw]
  ring

private lemma dist_sq_toE3_segment_other (M : IntMesh) (pv pu pw : Vec3Z) (t : ℝ) :
    (dist (M.toE3 pv) ((1 - t) • M.toE3 pu + t • M.toE3 pw)) ^ 2 =
      ((M.scale : ℝ)⁻¹) ^ 2 *
        ((distSqZ pv pw : ℝ) +
          2 * (1 - t) * ((dotZ (subZ pv pu) (subZ pw pu) : ℝ) - (normSqZ (subZ pw pu) : ℝ)) +
          (1 - t) ^ 2 * (normSqZ (subZ pw pu) : ℝ)) := by
  rw [dist_sq_toE3_segment]
  congr 1
  have hdist : (distSqZ pv pw : ℝ) =
      (normSqZ (subZ pv pu) : ℝ) - 2 * (dotZ (subZ pv pu) (subZ pw pu) : ℝ) +
        (normSqZ (subZ pw pu) : ℝ) := by
    have hz : distSqZ pv pw =
        normSqZ (subZ pv pu) - 2 * dotZ (subZ pv pu) (subZ pw pu) + normSqZ (subZ pw pu) := by
      rcases pv with ⟨v1, v2, v3⟩
      rcases pu with ⟨u1, u2, u3⟩
      rcases pw with ⟨w1, w2, w3⟩
      simp only [distSqZ, normSqZ, dotZ, subZ]
      ring
    exact_mod_cast hz
  rw [hdist]
  ring

private lemma checkVertEdgeFeature_sound (M : IntMesh)
    {pv pu pw : Vec3Z} (hvu : pv ≠ pu) (hvw : pv ≠ pw)
    {lhsSq rhsMul thr : ℤ} (hrhs_pos : 0 < rhsMul)
    (hthr_nn : 0 ≤ thr) (hthr_sq : lhsSq ≤ rhsMul * (thr * thr))
    (hcheck : checkVertEdgeFeature pv pu pw (subZ pw pu) (normSqZ (subZ pw pu))
      lhsSq (lhsSq * normSqZ (subZ pw pu)) rhsMul thr = true)
    {x : E3} (hx : x ∈ segment ℝ (M.toE3 pu) (M.toE3 pw)) :
    ((M.scale : ℝ)⁻¹) ^ 2 * (lhsSq : ℝ) ≤
      (rhsMul : ℝ) * (dist (M.toE3 pv) x) ^ 2 := by
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := hx
  have ha_eq : a = 1 - b := by linarith
  subst ha_eq
  have hb_le : b ≤ 1 := by linarith
  have hscale_nn : 0 ≤ ((M.scale : ℝ)⁻¹) ^ 2 := by positivity
  have hrhs_posR : (0 : ℝ) < (rhsMul : ℝ) := by exact_mod_cast hrhs_pos
  have hthr_sqR : (lhsSq : ℝ) ≤ (rhsMul : ℝ) * (thr : ℝ) ^ 2 := by
    have h1 : (lhsSq : ℝ) ≤ ((rhsMul * (thr * thr) : ℤ) : ℝ) := by exact_mod_cast hthr_sq
    push_cast at h1
    nlinarith
  unfold checkVertEdgeFeature at hcheck
  by_cases hsep : (sep1D pv.1 pu.1 pw.1 thr || sep1D pv.2.1 pu.2.1 pw.2.1 thr ||
      sep1D pv.2.2 pu.2.2 pw.2.2 thr) = true
  · have hcoords := dist_sq_toE3_ge_coord M pv pu pw b
    simp only [Bool.or_eq_true] at hsep
    have hfinish : ∀ {c : ℝ}, (thr : ℝ) ^ 2 ≤ c →
        ((M.scale : ℝ)⁻¹) ^ 2 * c ≤
          (dist (M.toE3 pv) ((1 - b) • M.toE3 pu + b • M.toE3 pw)) ^ 2 →
        ((M.scale : ℝ)⁻¹) ^ 2 * (lhsSq : ℝ) ≤
          (rhsMul : ℝ) * (dist (M.toE3 pv) ((1 - b) • M.toE3 pu + b • M.toE3 pw)) ^ 2 := by
      intro c hc1 hc2
      calc
        ((M.scale : ℝ)⁻¹) ^ 2 * (lhsSq : ℝ)
            ≤ ((M.scale : ℝ)⁻¹) ^ 2 * ((rhsMul : ℝ) * (thr : ℝ) ^ 2) :=
              mul_le_mul_of_nonneg_left hthr_sqR hscale_nn
        _ = (rhsMul : ℝ) * (((M.scale : ℝ)⁻¹) ^ 2 * (thr : ℝ) ^ 2) := by ring
        _ ≤ (rhsMul : ℝ) * (((M.scale : ℝ)⁻¹) ^ 2 * c) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hc1 hscale_nn) (le_of_lt hrhs_posR)
        _ ≤ (rhsMul : ℝ) * (dist (M.toE3 pv) ((1 - b) • M.toE3 pu + b • M.toE3 pw)) ^ 2 :=
              mul_le_mul_of_nonneg_left hc2 (le_of_lt hrhs_posR)
    rcases hsep with (hs | hs) | hs
    · exact hfinish (sep1D_sq_le hb hb_le hthr_nn hs) hcoords.1
    · exact hfinish (sep1D_sq_le hb hb_le hthr_nn hs) hcoords.2.1
    · exact hfinish (sep1D_sq_le hb hb_le hthr_nn hs) hcoords.2.2
  · simp only [hsep] at hcheck
    have hnot : ((pv == pu) || (pv == pw)) = false := by simp [hvu, hvw]
    rw [hnot] at hcheck
    simp only [Bool.false_eq_true, ↓reduceIte] at hcheck
    have hlen_nn : (0 : ℝ) ≤ (normSqZ (subZ pw pu) : ℝ) := by
      have hz : 0 ≤ normSqZ (subZ pw pu) := by
        rcases pw with ⟨w1, w2, w3⟩
        rcases pu with ⟨u1, u2, u3⟩
        simp only [normSqZ, dotZ, subZ]
        nlinarith
      exact_mod_cast hz
    set d := subZ pw pu
    set r := subZ pv pu
    set lenSq := normSqZ d
    set proj := dotZ r d
    by_cases h1 : proj ≤ 0
    · simp only [h1, ↓reduceIte, decide_eq_true_eq] at hcheck
      have hcheckR : (lhsSq : ℝ) ≤ (rhsMul : ℝ) * (normSqZ r : ℝ) := by exact_mod_cast hcheck
      have hprojR : (proj : ℝ) ≤ 0 := by exact_mod_cast h1
      rw [dist_sq_toE3_segment]
      have hquad : (normSqZ r : ℝ) ≤
          (normSqZ r : ℝ) - 2 * b * (proj : ℝ) + b ^ 2 * (lenSq : ℝ) := by
        nlinarith [sq_nonneg b]
      have hmul : (lhsSq : ℝ) ≤
          (rhsMul : ℝ) * ((normSqZ r : ℝ) - 2 * b * (proj : ℝ) + b ^ 2 * (lenSq : ℝ)) := by
        nlinarith
      nlinarith
    · simp only [h1, ↓reduceIte] at hcheck
      by_cases h2 : lenSq ≤ proj
      · simp only [h2, ↓reduceIte, decide_eq_true_eq] at hcheck
        have hcheckR : (lhsSq : ℝ) ≤ (rhsMul : ℝ) * (distSqZ pv pw : ℝ) := by exact_mod_cast hcheck
        have h2R : (lenSq : ℝ) ≤ (proj : ℝ) := by exact_mod_cast h2
        rw [dist_sq_toE3_segment_other]
        have hquad : (distSqZ pv pw : ℝ) ≤
            (distSqZ pv pw : ℝ) + 2 * (1 - b) * ((proj : ℝ) - (lenSq : ℝ)) +
              (1 - b) ^ 2 * (lenSq : ℝ) := by
          nlinarith [sq_nonneg (1 - b)]
        have hmul : (lhsSq : ℝ) ≤
            (rhsMul : ℝ) * ((distSqZ pv pw : ℝ) + 2 * (1 - b) * ((proj : ℝ) - (lenSq : ℝ)) +
              (1 - b) ^ 2 * (lenSq : ℝ)) := by
          nlinarith
        nlinarith
      · simp only [h2, ↓reduceIte, decide_eq_true_eq] at hcheck
        have hlen_posZ : 0 < lenSq := by omega
        have hlen_posR : (0 : ℝ) < (lenSq : ℝ) := by exact_mod_cast hlen_posZ
        have hcheckR : (lhsSq : ℝ) * (lenSq : ℝ) ≤ (rhsMul : ℝ) * (normSqZ (crossZ r d) : ℝ) := by
          exact_mod_cast hcheck
        have hlag : (lenSq : ℝ) * (normSqZ r : ℝ) - (proj : ℝ) * (proj : ℝ) =
            (normSqZ (crossZ r d) : ℝ) := by
          exact_mod_cast lagrange_normSqZ_crossZ r d
        have hcs : (normSqZ (crossZ r d) : ℝ) ≤
            (lenSq : ℝ) * ((normSqZ r : ℝ) - 2 * b * (proj : ℝ) + b ^ 2 * (lenSq : ℝ)) := by
          nlinarith [sq_nonneg (b * (lenSq : ℝ) - (proj : ℝ))]
        have hmul_len : (lhsSq : ℝ) * (lenSq : ℝ) ≤
            ((rhsMul : ℝ) * ((normSqZ r : ℝ) - 2 * b * (proj : ℝ) + b ^ 2 * (lenSq : ℝ))) *
              (lenSq : ℝ) := by
          nlinarith
        have hmul : (lhsSq : ℝ) ≤
            (rhsMul : ℝ) * ((normSqZ r : ℝ) - 2 * b * (proj : ℝ) + b ^ 2 * (lenSq : ℝ)) := by
          nlinarith
        rw [dist_sq_toE3_segment]
        nlinarith

theorem checkFeatureSizeSlice_spec (M : IntMesh) (ts : List (ℕ × ℕ × ℕ))
    (dMaxSq ρ_num : ℤ) (ρ_den : ℕ) (thr : ℤ)
    (h : checkFeatureSizeSlice M.verts ts dMaxSq ρ_num ρ_den thr = true) :
    (0 ≤ thr ∧ ρ_num * ρ_num * dMaxSq ≤ ((ρ_den : ℤ) * (ρ_den : ℤ)) * (thr * thr)) ∧
    ∀ t ∈ ts,
      (t.1 < t.2.1 → checkEdgeFeatureAllVerts M.verts (M.ptZ t.1) (M.ptZ t.2.1)
        (ρ_num * ρ_num * dMaxSq) ((ρ_den : ℤ) * (ρ_den : ℤ)) thr = true) ∧
      (t.2.1 < t.2.2 → checkEdgeFeatureAllVerts M.verts (M.ptZ t.2.1) (M.ptZ t.2.2)
        (ρ_num * ρ_num * dMaxSq) ((ρ_den : ℤ) * (ρ_den : ℤ)) thr = true) ∧
      (t.2.2 < t.1 → checkEdgeFeatureAllVerts M.verts (M.ptZ t.2.2) (M.ptZ t.1)
        (ρ_num * ρ_num * dMaxSq) ((ρ_den : ℤ) * (ρ_den : ℤ)) thr = true) := by
  simp only [checkFeatureSizeSlice, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  refine ⟨⟨h.1.1, h.1.2⟩, fun ⟨a, b, c⟩ ht => ?_⟩
  obtain ⟨⟨hab, hbc⟩, hca⟩ := h.2 (a, b, c) ht
  refine ⟨fun hlt => ?_, fun hlt => ?_, fun hlt => ?_⟩
  · simpa only [hlt, ↓reduceIte, BitTree.getD_ofList, IntMesh.ptZ] using hab
  · simpa only [hlt, ↓reduceIte, BitTree.getD_ofList, IntMesh.ptZ] using hbc
  · simpa only [hlt, ↓reduceIte, BitTree.getD_ofList, IntMesh.ptZ] using hca

private lemma mem_fwdEdges_iff {tris : List (ℕ × ℕ × ℕ)} {i j : ℕ} :
    (i, j) ∈ fwdEdges tris ↔
      ∃ t ∈ tris, (i = t.1 ∧ j = t.2.1) ∨ (i = t.2.1 ∧ j = t.2.2) ∨ (i = t.2.2 ∧ j = t.1) := by
  simp only [fwdEdges, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq]

private lemma mem_revEdges_iff {tris : List (ℕ × ℕ × ℕ)} {i j : ℕ} :
    (i, j) ∈ revEdges tris ↔
      ∃ t ∈ tris, (i = t.2.1 ∧ j = t.1) ∨ (i = t.2.2 ∧ j = t.2.1) ∨ (i = t.1 ∧ j = t.2.2) := by
  simp only [revEdges, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq]

/-- Certify `MinFeatureSizeGE M.vertSet ρ` for any `ρ ≤ ρ_num / ρ_den` (`0 ≤ ρ_num`, `0 < ρ_den`),
given structural + convexity proofs, a diameter-squared check `checkDiamSqLE`, threshold bounds
`0 ≤ thr` and `ρ_num² * dMaxSq ≤ ρ_den² * thr²`, and a per-triangle ordered-edge feature-size
certificate (either single-shot or stitched from chunks). -/
theorem IntMesh.minFeatureSizeGE_of_checks (M : IntMesh)
    {ρ : ℝ} {dMaxSq ρ_num : ℤ} {ρ_den : ℕ} {thr : ℤ}
    (hden : 0 < ρ_den) (hρ : ρ ≤ (ρ_num : ℝ) / (ρ_den : ℝ)) (hρ_num : 0 ≤ ρ_num)
    (hthr_nn : 0 ≤ thr)
    (hthr_sq : ρ_num * ρ_num * dMaxSq ≤ ((ρ_den : ℤ) * (ρ_den : ℤ)) * (thr * thr))
    (hstruct : M.checkStructure = true)
    (hconv : ∀ t ∈ M.tris, checkFaceConvexAt M.verts (M.ptZ t.1) (M.ptZ t.2.1) (M.ptZ t.2.2) = true)
    (hdiam : checkDiamSqLE M.verts dMaxSq = true)
    (hfeat : ∀ t ∈ M.tris,
      (t.1 < t.2.1 → checkEdgeFeatureAllVerts M.verts (M.ptZ t.1) (M.ptZ t.2.1)
        (ρ_num * ρ_num * dMaxSq) ((ρ_den : ℤ) * (ρ_den : ℤ)) thr = true) ∧
      (t.2.1 < t.2.2 → checkEdgeFeatureAllVerts M.verts (M.ptZ t.2.1) (M.ptZ t.2.2)
        (ρ_num * ρ_num * dMaxSq) ((ρ_den : ℤ) * (ρ_den : ℤ)) thr = true) ∧
      (t.2.2 < t.1 → checkEdgeFeatureAllVerts M.verts (M.ptZ t.2.2) (M.ptZ t.1)
        (ρ_num * ρ_num * dMaxSq) ((ρ_den : ℤ) * (ρ_den : ℤ)) thr = true)) :
    MinFeatureSizeGE M.vertSet ρ := by
  have hfaces := M.faces_eq_faceFinsets_of_checks hstruct hconv
  have hmani : M.checkClosedManifold = true := by
    simp only [IntMesh.checkStructure, Bool.and_eq_true] at hstruct
    exact hstruct.1.1.2
  have hperm := (M.closedManifold_spec hmani).2
  have hfwd_edge : ∀ i j : ℕ, (i, j) ∈ fwdEdges M.tris → i < j →
      checkEdgeFeatureAllVerts M.verts (M.ptZ i) (M.ptZ j)
        (ρ_num * ρ_num * dMaxSq) ((ρ_den : ℤ) * (ρ_den : ℤ)) thr = true := by
    intro i j hmem hlt
    obtain ⟨t, ht, hcase⟩ := mem_fwdEdges_iff.mp hmem
    rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact (hfeat t ht).1 hlt
    · exact (hfeat t ht).2.1 hlt
    · exact (hfeat t ht).2.2 hlt
  have hpair_edge : ∀ {i j : ℕ},
      ((i, j) ∈ fwdEdges M.tris ∨ (i, j) ∈ revEdges M.tris) → i ≠ j →
      ∀ {v : E3}, v ∈ M.vertSet → v ≠ M.pt i → v ≠ M.pt j →
      ∀ {x : E3}, x ∈ segment ℝ (M.pt i) (M.pt j) →
      ((M.scale : ℝ)⁻¹) ^ 2 * ((ρ_num * ρ_num * dMaxSq : ℤ) : ℝ) ≤
        (((ρ_den : ℤ) * (ρ_den : ℤ) : ℤ) : ℝ) * (dist v x) ^ 2 := by
    intro i j hij hne v hv hvi hvj x hx
    unfold IntMesh.vertSet at hv
    rw [List.mem_toFinset, List.mem_map] at hv
    obtain ⟨pv, hpv, rfl⟩ := hv
    have hrhs_pos : (0 : ℤ) < (ρ_den : ℤ) * (ρ_den : ℤ) := by positivity
    have hfwd_both : (i, j) ∈ fwdEdges M.tris ∧ (j, i) ∈ fwdEdges M.tris := by
      rcases hij with hf | hr
      · refine ⟨hf, ?_⟩
        rw [hperm.mem_iff]
        obtain ⟨t, ht, hcase⟩ := mem_fwdEdges_iff.mp hf
        rw [mem_revEdges_iff]
        rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨t, ht, Or.inl ⟨rfl, rfl⟩⟩
        · exact ⟨t, ht, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
        · exact ⟨t, ht, Or.inr (Or.inr ⟨rfl, rfl⟩)⟩
      · refine ⟨hperm.mem_iff.mpr hr, ?_⟩
        obtain ⟨t, ht, hcase⟩ := mem_revEdges_iff.mp hr
        rw [mem_fwdEdges_iff]
        rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨t, ht, Or.inl ⟨rfl, rfl⟩⟩
        · exact ⟨t, ht, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
        · exact ⟨t, ht, Or.inr (Or.inr ⟨rfl, rfl⟩)⟩
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · have hall := hfwd_edge i j hfwd_both.1 hlt
      simp only [checkEdgeFeatureAllVerts, List.all_eq_true] at hall
      have hchk := hall pv hpv
      have hpvi : pv ≠ M.ptZ i := fun h => hvi (by simp [IntMesh.pt, h])
      have hpvj : pv ≠ M.ptZ j := fun h => hvj (by simp [IntMesh.pt, h])
      exact checkVertEdgeFeature_sound M hpvi hpvj hrhs_pos hthr_nn hthr_sq hchk hx
    · have hall := hfwd_edge j i hfwd_both.2 hgt
      simp only [checkEdgeFeatureAllVerts, List.all_eq_true] at hall
      have hchk := hall pv hpv
      have hpvj : pv ≠ M.ptZ j := fun h => hvj (by simp [IntMesh.pt, h])
      have hpvi : pv ≠ M.ptZ i := fun h => hvi (by simp [IntMesh.pt, h])
      rw [segment_symm] at hx
      exact checkVertEdgeFeature_sound M hpvj hpvi hrhs_pos hthr_nn hthr_sq hchk hx
  intro T hT u hu w hw huw v hv hvu hvw x hx a ha b hb
  rw [hfaces, IntMesh.faceFinsets, List.mem_toFinset, List.mem_map] at hT
  obtain ⟨⟨ta, tb, tc⟩, ht, rfl⟩ := hT
  have hseg_bound :
      ((M.scale : ℝ)⁻¹) ^ 2 * ((ρ_num * ρ_num * dMaxSq : ℤ) : ℝ) ≤
        (((ρ_den : ℤ) * (ρ_den : ℤ) : ℤ) : ℝ) * (dist v x) ^ 2 := by
    simp only [IntMesh.triFinset, Finset.mem_insert, Finset.mem_singleton] at hu hw
    rcases hu with rfl | rfl | rfl <;> rcases hw with rfl | rfl | rfl
    · exact absurd rfl huw
    · exact hpair_edge (Or.inl (mem_fwdEdges_iff.mpr ⟨(ta, tb, tc), ht, Or.inl ⟨rfl, rfl⟩⟩))
        (fun h => huw (congrArg M.pt h)) hv hvu hvw hx
    · exact hpair_edge (Or.inr (mem_revEdges_iff.mpr ⟨(ta, tb, tc), ht, Or.inr (Or.inr ⟨rfl, rfl⟩)⟩))
        (fun h => huw (congrArg M.pt h)) hv hvu hvw hx
    · exact hpair_edge (Or.inr (mem_revEdges_iff.mpr ⟨(ta, tb, tc), ht, Or.inl ⟨rfl, rfl⟩⟩))
        (fun h => huw (congrArg M.pt h)) hv hvu hvw hx
    · exact absurd rfl huw
    · exact hpair_edge (Or.inl (mem_fwdEdges_iff.mpr ⟨(ta, tb, tc), ht, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩))
        (fun h => huw (congrArg M.pt h)) hv hvu hvw hx
    · exact hpair_edge (Or.inl (mem_fwdEdges_iff.mpr ⟨(ta, tb, tc), ht, Or.inr (Or.inr ⟨rfl, rfl⟩)⟩))
        (fun h => huw (congrArg M.pt h)) hv hvu hvw hx
    · exact hpair_edge (Or.inr (mem_revEdges_iff.mpr ⟨(ta, tb, tc), ht, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩))
        (fun h => huw (congrArg M.pt h)) hv hvu hvw hx
    · exact absurd rfl huw
  unfold IntMesh.vertSet at ha hb
  rw [List.mem_toFinset, List.mem_map] at ha hb
  obtain ⟨av, hav, rfl⟩ := ha
  obtain ⟨bv, hbv, rfl⟩ := hb
  simp only [checkDiamSqLE, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hdiam
  have hab_le : (distSqZ av bv : ℝ) ≤ (dMaxSq : ℝ) := by exact_mod_cast hdiam.2 av hav bv hbv
  have hdist_ab : (dist (M.toE3 av) (M.toE3 bv)) ^ 2 =
      ((M.scale : ℝ)⁻¹) ^ 2 * (distSqZ av bv : ℝ) := by
    rw [dist_eq_norm]
    unfold IntMesh.toE3
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (le_of_lt M.scale_pos_real)),
      mul_pow, ← toE3Raw_sub, norm_sq_toE3Raw, distSqZ]
  have hden_pos : (0 : ℝ) < (ρ_den : ℝ) := Nat.cast_pos.mpr hden
  have hρ_num_nn : (0 : ℝ) ≤ (ρ_num : ℝ) := by exact_mod_cast hρ_num
  have hstep : ((ρ_num : ℝ) / (ρ_den : ℝ)) * dist (M.toE3 av) (M.toE3 bv) ≤ dist v x := by
    have hsq_le : (((ρ_num : ℝ) / (ρ_den : ℝ)) * dist (M.toE3 av) (M.toE3 bv)) ^ 2 ≤
        (dist v x) ^ 2 := by
      rw [mul_pow, div_pow, hdist_ab]
      have hscale_nn : 0 ≤ ((M.scale : ℝ)⁻¹) ^ 2 := by positivity
      have h1 : (ρ_num : ℝ) ^ 2 * (((M.scale : ℝ)⁻¹) ^ 2 * (distSqZ av bv : ℝ)) ≤
          ((M.scale : ℝ)⁻¹) ^ 2 * ((ρ_num * ρ_num * dMaxSq : ℤ) : ℝ) := by
        have hc : (0 : ℝ) ≤ (ρ_num : ℝ) ^ 2 * ((M.scale : ℝ)⁻¹) ^ 2 := by positivity
        push_cast
        have heq1 : (ρ_num : ℝ) ^ 2 * (((M.scale : ℝ)⁻¹) ^ 2 * (distSqZ av bv : ℝ)) =
            ((ρ_num : ℝ) ^ 2 * ((M.scale : ℝ)⁻¹) ^ 2) * (distSqZ av bv : ℝ) := by ring
        have heq2 : ((M.scale : ℝ)⁻¹) ^ 2 * ((ρ_num : ℝ) * (ρ_num : ℝ) * (dMaxSq : ℝ)) =
            ((ρ_num : ℝ) ^ 2 * ((M.scale : ℝ)⁻¹) ^ 2) * (dMaxSq : ℝ) := by ring
        rw [heq1, heq2]
        exact mul_le_mul_of_nonneg_left hab_le hc
      have h2 : (ρ_num : ℝ) ^ 2 * (((M.scale : ℝ)⁻¹) ^ 2 * (distSqZ av bv : ℝ)) ≤
          (ρ_den : ℝ) ^ 2 * (dist v x) ^ 2 := by
        have hcast : (((ρ_den : ℤ) * (ρ_den : ℤ) : ℤ) : ℝ) = (ρ_den : ℝ) ^ 2 := by
          push_cast; ring
        rw [hcast] at hseg_bound
        linarith
      rw [div_mul_eq_mul_div, div_le_iff₀ (pow_pos hden_pos 2)]
      linarith
    have h_lhs_nn : 0 ≤ ((ρ_num : ℝ) / (ρ_den : ℝ)) * dist (M.toE3 av) (M.toE3 bv) :=
      mul_nonneg (div_nonneg hρ_num_nn (le_of_lt hden_pos)) dist_nonneg
    nlinarith [dist_nonneg (x := v) (y := x)]
  exact le_trans (mul_le_mul_of_nonneg_right hρ dist_nonneg) hstep

/-- Single-shot convenience wrapper for `IntMesh.minFeatureSizeGE_of_checks`. -/
theorem IntMesh.minFeatureSizeGE_of_check (M : IntMesh)
    {ρ : ℝ} {dMaxSq ρ_num : ℤ} {ρ_den : ℕ} {thr : ℤ}
    (hden : 0 < ρ_den) (hρ : ρ ≤ (ρ_num : ℝ) / (ρ_den : ℝ)) (hρ_num : 0 ≤ ρ_num)
    (hstruct : M.checkStructure = true)
    (hconv : ∀ t ∈ M.tris, checkFaceConvexAt M.verts (M.ptZ t.1) (M.ptZ t.2.1) (M.ptZ t.2.2) = true)
    (hdiam : checkDiamSqLE M.verts dMaxSq = true)
    (hfeat : checkFeatureSizeSlice M.verts M.tris dMaxSq ρ_num ρ_den thr = true) :
    MinFeatureSizeGE M.vertSet ρ :=
  let hspec := checkFeatureSizeSlice_spec M M.tris dMaxSq ρ_num ρ_den thr hfeat
  M.minFeatureSizeGE_of_checks hden hρ hρ_num hspec.1.1 hspec.1.2 hstruct hconv hdiam hspec.2

/-! ## Chunked Pairwise Distance Checker (`dMinSq` + `dMaxSq`) -/

/-- Check pairwise distance bounds `dMinSq ≤ distSqZ p q ≤ dMaxSq` (`p ≠ q`) for all `p ∈ slice`
and `q ∈ allVerts`. Designed for chunked verification on larger meshes (`V ≥ 150`). -/
@[expose] def checkVertPairsSlice (slice allVerts : List Vec3Z) (dMinSq dMaxSq : ℤ) : Bool :=
  slice.all fun p => allVerts.all fun q =>
    decide (distSqZ p q ≤ dMaxSq) && ((p == q) || decide (dMinSq ≤ distSqZ p q))

theorem checkVertPairsSlice_spec (slice allVerts : List Vec3Z) (dMinSq dMaxSq : ℤ)
    (h : checkVertPairsSlice slice allVerts dMinSq dMaxSq = true) :
    ∀ p ∈ slice, ∀ q ∈ allVerts,
      (decide (distSqZ p q ≤ dMaxSq) && ((p == q) || decide (dMinSq ≤ distSqZ p q))) = true := by
  intro p hp q hq
  simp only [checkVertPairsSlice, List.all_eq_true] at h
  exact h p hp q hq

theorem checkEdgeRatio_of_pairs (verts : List Vec3Z) (dMinSq dMaxSq ρ_num : ℤ) (ρ_den : ℕ)
    (hmin : 0 ≤ dMinSq) (hmax : 0 ≤ dMaxSq)
    (hrat : ρ_num * ρ_num * dMaxSq ≤ (ρ_den : ℤ) * (ρ_den : ℤ) * dMinSq)
    (hpairs : ∀ p ∈ verts, ∀ q ∈ verts,
      (decide (distSqZ p q ≤ dMaxSq) && ((p == q) || decide (dMinSq ≤ distSqZ p q))) = true) :
    checkEdgeRatio verts dMinSq dMaxSq ρ_num ρ_den = true := by
  simp only [checkEdgeRatio, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  refine ⟨⟨⟨hmin, hmax⟩, hrat⟩, fun p hp q hq => ?_⟩
  have h := hpairs p hp q hq
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact h

theorem checkDiamSqLE_of_pairs (verts : List Vec3Z) (dMinSq dMaxSq : ℤ)
    (hmax : 0 ≤ dMaxSq)
    (hpairs : ∀ p ∈ verts, ∀ q ∈ verts,
      (decide (distSqZ p q ≤ dMaxSq) && ((p == q) || decide (dMinSq ≤ distSqZ p q))) = true) :
    checkDiamSqLE verts dMaxSq = true := by
  simp only [checkDiamSqLE, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  refine ⟨hmax, fun p hp q hq => ?_⟩
  have h := hpairs p hp q hq
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1

end Durer

end
