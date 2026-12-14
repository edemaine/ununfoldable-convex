module

public import Durer.PolygonalPolytope
public import Durer.AsymptoticCapBridge.TwoStrongTwoWeakBridge

import Mathlib.Topology.Order.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

public section

/-!
# Polygonal Cap Lift & Flat-Edge-Avoiding LRAT Bridges (`Durer.AsymptoticCapBridge.PolygonalCapLift`)

Bridges polygonal developments on non-triangulated convex caps to the triangulated `CapComplex`
machinery (`Durer.Forest`, `Durer.Asymptotic`, `Durer.AsymptoticCapBridge.RatCert`,
`Durer.AsymptoticCapBridge.TwoStrongTwoWeakBridge`):

1. **Planar Polygon Fan Non-Overlap & Polygonal-to-Triangulated Lift (`triDevOfPoly`):**
   Given a polygonal `IsNet` `φ` on a cap's polygonal facets (fan-triangulated into `C : CapComplex`
   with `owner : C.FaceIdx → Fin capPolys.length` and internal fan diagonals `flatEdges`), lifts `φ`
   to a triangulated non-overlapping development `ψ` on `C.faceFinsets pts` together with a
   rim-rooted cut forest `(par, T)` that **never cuts any flat fan diagonal** (`∀ e ∈ flatEdges,
   par e.1 ≠ e.2 ∧ par e.2 ≠ e.1`)!
2. **Polygonal Strong Cap LRAT Bridge (`polygonal_asymptotic_cap_no_isNet_of_chunked_lrat`):**
   Direct frame extraction from explicit `(par, T)` plus `checkPolyOrigRange` (accepting 1-literal
   `¬ P(z, w)` flat-edge unit clauses alongside `checkOrigClauseAuto`).
3. **Polygonal Weak Cap `Ival P` Continuity + LRAT Bridge (`polygonal_weakCap_no_isNet_near_zero`):**
   Reuses `weakPathCert_sound_near_zero` and `checkWeakOrigRange_sound` (with `count = 1`) plus
   1-literal `¬ P(z, w)` flat-edge unit clauses.
-/

namespace Durer.AsymptoticCapBridge

open Durer Durer.Cert Durer.Asymptotic Durer.Interval Durer.Finite3D Durer.Finite3DCapBridge

/-! ## Section 1: Planar Polygon Fan Non-Overlap & Polygonal-to-Triangulated Lift -/

open Classical in
/-- Geometric 3D vertex finset of a local cap polygon `P : List (Fin n)`. -/
@[expose] noncomputable def capPolyFinset {n : ℕ} (pts : Fin n → E3) (P : List (Fin n)) : Finset E3 :=
  (P.map pts).toFinset

open Classical in
/-- Finset of all geometric polygons of a cap under `pts`. -/
@[expose] noncomputable def capPolyFinsets {n : ℕ} (pts : Fin n → E3) (polys : List (List (Fin n))) :
    Finset (Finset E3) :=
  (polys.map (capPolyFinset pts)).toFinset

lemma mem_capPolyFinset_iff {n : ℕ} {pts : Fin n → E3} (hpts : Function.Injective pts)
    (P : List (Fin n)) (v : Fin n) :
    pts v ∈ capPolyFinset pts P ↔ v ∈ P := by
  unfold capPolyFinset
  rw [List.mem_toFinset, List.mem_map]
  constructor
  · rintro ⟨w, hw, hEq⟩; rwa [← hpts hEq]
  · intro hv; exact ⟨v, hv, rfl⟩

/-- Algebraic Binet–Cauchy identity relating `det2` of `placePlane 0 (mkE2 ‖p1 - p0‖ 0) p0 p1 n`
to `inner ℝ n (crossR (x - p0) (y - p0))`. -/
private lemma binet_plane_det (n u₁ a b : E3) (hu₁ : ‖u₁‖ = 1) (hnu₁ : inner ℝ n u₁ = 0) :
    inner ℝ a u₁ * inner ℝ b (crossR n u₁) - inner ℝ a (crossR n u₁) * inner ℝ b u₁ =
      inner ℝ n (crossR a b) := by
  have hu1sq : u₁ 0 ^ 2 + u₁ 1 ^ 2 + u₁ 2 ^ 2 = 1 := by
    rw [← norm_sq_E3, hu₁, one_pow]
  have hnu' : n 0 * u₁ 0 + n 1 * u₁ 1 + n 2 * u₁ 2 = 0 := by rwa [inner_E3] at hnu₁
  rw [inner_E3, inner_E3, inner_E3, inner_E3, inner_E3]
  simp only [crossR_zero, crossR_one, crossR_two]
  have halg :
      (a 0 * u₁ 0 + a 1 * u₁ 1 + a 2 * u₁ 2) *
        (b 0 * (n 1 * u₁ 2 - n 2 * u₁ 1) + b 1 * (n 2 * u₁ 0 - n 0 * u₁ 2) +
          b 2 * (n 0 * u₁ 1 - n 1 * u₁ 0)) -
      (a 0 * (n 1 * u₁ 2 - n 2 * u₁ 1) + a 1 * (n 2 * u₁ 0 - n 0 * u₁ 2) +
          a 2 * (n 0 * u₁ 1 - n 1 * u₁ 0)) *
        (b 0 * u₁ 0 + b 1 * u₁ 1 + b 2 * u₁ 2) -
      (n 0 * (a 1 * b 2 - a 2 * b 1) + n 1 * (a 2 * b 0 - a 0 * b 2) +
          n 2 * (a 0 * b 1 - a 1 * b 0)) *
        (u₁ 0 ^ 2 + u₁ 1 ^ 2 + u₁ 2 ^ 2) =
      -(n 0 * u₁ 0 + n 1 * u₁ 1 + n 2 * u₁ 2) *
        (u₁ 0 * (a 1 * b 2 - a 2 * b 1) + u₁ 1 * (a 2 * b 0 - a 0 * b 2) +
          u₁ 2 * (a 0 * b 1 - a 1 * b 0)) := by ring
  rw [hu1sq, mul_one, hnu', neg_zero, zero_mul] at halg
  linarith

private lemma det2_placePlane_std {p0 p1 n : E3} (hp01 : p0 ≠ p1) (_hn : n ≠ 0)
    (hnp : inner ℝ n (p1 - p0) = 0) (x y : E3) :
    let g := placePlane 0 (mkE2 ‖p1 - p0‖ 0) p0 p1 n
    det2 (g p0) (g x) (g y) = ‖n‖⁻¹ * inner ℝ n (crossR (x - p0) (y - p0)) := by
  intro g
  set L := ‖p1 - p0‖
  have hL : 0 < L := norm_pos_iff.mpr (sub_ne_zero.mpr hp01.symm)
  set u₁ := L⁻¹ • (p1 - p0)
  have hu₁ : ‖u₁‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hL.le), inv_mul_cancel₀ hL.ne']
  have hnu₁ : inner ℝ n u₁ = 0 := by rw [real_inner_smul_right, hnp, mul_zero]
  have he1 : L⁻¹ • (mkE2 L 0 - (0 : E2)) = mkE2 1 0 := by
    apply e2_ext
    · simp [mkE2_apply_zero, inv_mul_cancel₀ hL.ne']
    · simp [mkE2_apply_one]
  have he2 : rot90E2 (mkE2 1 0) = mkE2 0 1 := by
    apply e2_ext <;> simp [rot90E2, mkE2_apply_zero, mkE2_apply_one]
  have hg_eval : ∀ z : E3, g z 0 = inner ℝ (z - p0) u₁ ∧
      g z 1 = ‖n‖⁻¹ * inner ℝ (z - p0) (crossR n u₁) := by
    intro z
    have hgz : g z = inner ℝ (z - p0) u₁ • mkE2 1 0 +
        inner ℝ (z - p0) (‖n‖⁻¹ • crossR n u₁) • mkE2 0 1 := by
      dsimp only [g, placePlane]
      rw [show ‖p1 - p0‖ = L from rfl, he1, he2, zero_add]
    rw [hgz]
    constructor
    · simp [mkE2_apply_zero]
    · simp [mkE2_apply_one, real_inner_smul_right]
  have hg0 : g p0 = 0 := placePlane_p 0 (mkE2 L 0) p0 p1 n
  rw [hg0]
  unfold det2
  rw [(hg_eval x).1, (hg_eval x).2, (hg_eval y).1, (hg_eval y).2]
  simp only [PiLp.zero_apply, sub_zero]
  have hbc := binet_plane_det n u₁ (x - p0) (y - p0) hu₁ hnu₁
  linear_combination ‖n‖⁻¹ * hbc

/-- 2D trilateration: two points in `E2` with identical distances to three non-collinear points
`a, b, c` must coincide! -/
private lemma e2_eq_of_dist_eq_three {a b c y₁ y₂ : E2} (hdet : det2 a b c ≠ 0)
    (ha : dist y₁ a = dist y₂ a) (hb : dist y₁ b = dist y₂ b) (hc : dist y₁ c = dist y₂ c) :
    y₁ = y₂ := by
  have hsq_a : (y₁ 0 - a 0) ^ 2 + (y₁ 1 - a 1) ^ 2 = (y₂ 0 - a 0) ^ 2 + (y₂ 1 - a 1) ^ 2 := by
    have := congrArg (· ^ 2) ha; rwa [e2_dist_sq, e2_dist_sq] at this
  have hsq_b : (y₁ 0 - b 0) ^ 2 + (y₁ 1 - b 1) ^ 2 = (y₂ 0 - b 0) ^ 2 + (y₂ 1 - b 1) ^ 2 := by
    have := congrArg (· ^ 2) hb; rwa [e2_dist_sq, e2_dist_sq] at this
  have hsq_c : (y₁ 0 - c 0) ^ 2 + (y₁ 1 - c 1) ^ 2 = (y₂ 0 - c 0) ^ 2 + (y₂ 1 - c 1) ^ 2 := by
    have := congrArg (· ^ 2) hc; rwa [e2_dist_sq, e2_dist_sq] at this
  have h1 : (y₁ 0 - y₂ 0) * (b 0 - a 0) + (y₁ 1 - y₂ 1) * (b 1 - a 1) = 0 := by linarith
  have h2 : (y₁ 0 - y₂ 0) * (c 0 - a 0) + (y₁ 1 - y₂ 1) * (c 1 - a 1) = 0 := by linarith
  unfold det2 at hdet
  have hx0 : (y₁ 0 - y₂ 0) * ((b 0 - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0)) = 0 := by
    linear_combination (c 1 - a 1) * h1 - (b 1 - a 1) * h2
  have hy0 : (y₁ 1 - y₂ 1) * ((b 0 - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0)) = 0 := by
    linear_combination -(c 0 - a 0) * h1 + (b 0 - a 0) * h2
  apply e2_ext
  · linarith [(mul_eq_zero.mp hx0).resolve_right hdet]
  · linarith [(mul_eq_zero.mp hy0).resolve_right hdet]

/-- Any distance-preserving map `f : E3 → E2` on a planar subset `S ⊆ E3` containing a
non-collinear triple `(p0, p1, p2)` agrees on `S` with `Ψ ∘ placePlane 0 (mkE2 ‖p1 - p0‖ 0) p0 p1 n`
for some 2D affine isometry equivalence `Ψ : E2 ≃ᵃⁱ[ℝ] E2`! -/
private lemma exists_affineIsometry_on_planar {p0 p1 p2 n : E3} {S : Set E3} {f : E3 → E2}
    (hp0 : p0 ∈ S) (hp1 : p1 ∈ S) (hp2 : p2 ∈ S)
    (hn : n ≠ 0) (hpos : 0 < inner ℝ n (crossR (p1 - p0) (p2 - p0)))
    (hcopl : ∀ x ∈ S, inner ℝ n (x - p0) = 0)
    (hiso : ∀ x ∈ S, ∀ y ∈ S, dist (f x) (f y) = dist x y) :
    ∃ Ψ : E2 ≃ᵃⁱ[ℝ] E2,
      ∀ x ∈ S, f x = Ψ (placePlane 0 (mkE2 ‖p1 - p0‖ 0) p0 p1 n x) := by
  have hp01 : p0 ≠ p1 := by
    intro h; rw [h, sub_self] at hpos
    have hcr0 : crossR (0 : E3) (p2 - p1) = 0 := by
      rw [E3_ext_iff]; refine ⟨?_, ?_, ?_⟩ <;> simp [crossR_zero, crossR_one, crossR_two]
    rw [hcr0, inner_zero_right] at hpos; exact lt_irrefl 0 hpos
  have hL : 0 < dist p0 p1 := dist_pos.mpr hp01
  set g := placePlane 0 (mkE2 ‖p1 - p0‖ 0) p0 p1 n
  have hdist01 : dist (0 : E2) (mkE2 ‖p1 - p0‖ 0) = dist p0 p1 := by
    have hsq : dist (0 : E2) (mkE2 ‖p1 - p0‖ 0) ^ 2 = dist p0 p1 ^ 2 := by
      rw [e2_dist_sq, dist_comm, dist_eq_norm]; simp [mkE2_apply_zero, mkE2_apply_one]
    nlinarith [dist_nonneg (x := (0 : E2)) (y := mkE2 ‖p1 - p0‖ 0), dist_nonneg (x := p0) (y := p1)]
  have hg_iso : ∀ x ∈ S, ∀ y ∈ S, dist (g x) (g y) = dist x y := by
    intro x hx y hy
    have hEq : ∀ z ∈ S, inner ℝ n z = inner ℝ n p0 := fun z hz => sub_eq_zero.mp (by rw [← inner_sub_right]; exact hcopl z hz)
    exact placePlane_isometry hp01 hn hdist01 rfl (hEq p1 hp1) (hEq x hx) (hEq y hy)
  have hdet_g : 0 < det2 (g p0) (g p1) (g p2) := by
    dsimp only [g]; rw [det2_placePlane_std hp01 hn (hcopl p1 hp1)]
    exact mul_pos (inv_pos.mpr (norm_pos_iff.mpr hn)) hpos
  have hdet_f_sq : det2 (f p0) (f p1) (f p2) ^ 2 = det2 (g p0) (g p1) (g p2) ^ 2 := by
    have hsq_eq : ∀ a b c : E2, det2 a b c ^ 2 =
        dist a b ^ 2 * dist a c ^ 2 -
        ((dist a b ^ 2 + dist a c ^ 2 - dist b c ^ 2) / 2) ^ 2 := by
      intro a b c; unfold det2
      rw [e2_dist_sq a b, e2_dist_sq a c, e2_dist_sq b c]; ring
    rw [hsq_eq, hsq_eq, hiso p0 hp0 p1 hp1, hiso p0 hp0 p2 hp2, hiso p1 hp1 p2 hp2,
      hg_iso p0 hp0 p1 hp1, hg_iso p0 hp0 p2 hp2, hg_iso p1 hp1 p2 hp2]
  have hdet_f_ne : det2 (f p0) (f p1) (f p2) ≠ 0 := by
    intro h0; rw [h0, zero_pow (by decide : 2 ≠ 0)] at hdet_f_sq
    nlinarith [sq_pos_of_pos hdet_g]
  have hex_Ψ : ∃ Ψ : E2 ≃ᵃⁱ[ℝ] E2,
      Ψ (g p0) = f p0 ∧ Ψ (g p1) = f p1 ∧ Ψ (g p2) = f p2 := by
    rcases lt_or_gt_of_ne hdet_f_ne with hneg | hpos_f
    · have hdet_ref : 0 < det2 (reflectX (f p0)) (reflectX (f p1)) (reflectX (f p2)) := by
        unfold det2 reflectX; simp only [mkE2_apply_zero, mkE2_apply_one]; unfold det2 at hneg; linarith
      obtain ⟨Φ, h0, h1, h2⟩ := exists_rigid_between_triangles hL
        (hg_iso p0 hp0 p1 hp1) (hg_iso p0 hp0 p2 hp2) (hg_iso p1 hp1 p2 hp2)
        (by rw [reflectX_dist]; exact hiso p0 hp0 p1 hp1)
        (by rw [reflectX_dist]; exact hiso p0 hp0 p2 hp2)
        (by rw [reflectX_dist]; exact hiso p1 hp1 p2 hp2)
        hdet_g hdet_ref
      have href : ∀ z : E2, reflectX (reflectX z) = z := fun z => by apply e2_ext <;> simp [reflectX]
      have htr : ∀ z : E2, (Φ.toAffineIsometryEquiv.trans reflectXAffineIsometryEquiv) z = reflectX (Φ.apply z) :=
        fun z => by
          rw [AffineIsometryEquiv.coe_trans, Function.comp_apply, reflectXAffineIsometryEquiv_apply,
            Rigid2D.toAffineIsometryEquiv_apply]
      refine ⟨Φ.toAffineIsometryEquiv.trans reflectXAffineIsometryEquiv, ?_, ?_, ?_⟩
      · rw [htr, h0, href]
      · rw [htr, h1, href]
      · rw [htr, h2, href]
    · obtain ⟨Φ, h0, h1, h2⟩ := exists_rigid_between_triangles hL
        (hg_iso p0 hp0 p1 hp1) (hg_iso p0 hp0 p2 hp2) (hg_iso p1 hp1 p2 hp2)
        (hiso p0 hp0 p1 hp1) (hiso p0 hp0 p2 hp2) (hiso p1 hp1 p2 hp2)
        hdet_g hpos_f
      exact ⟨Φ.toAffineIsometryEquiv,
        by simpa [Rigid2D.toAffineIsometryEquiv_apply] using h0,
        by simpa [Rigid2D.toAffineIsometryEquiv_apply] using h1,
        by simpa [Rigid2D.toAffineIsometryEquiv_apply] using h2⟩
  obtain ⟨Ψ, hΨ0, hΨ1, hΨ2⟩ := hex_Ψ
  refine ⟨Ψ, fun x hx => ?_⟩
  apply e2_eq_of_dist_eq_three hdet_f_ne
  · rw [hiso x hx p0 hp0, ← hΨ0, Ψ.isometry.dist_eq, hg_iso x hx p0 hp0]
  · rw [hiso x hx p1 hp1, ← hΨ1, Ψ.isometry.dist_eq, hg_iso x hx p1 hp1]
  · rw [hiso x hx p2 hp2, ← hΨ2, Ψ.isometry.dist_eq, hg_iso x hx p2 hp2]

/-- Two fan triangles `{o, a, m}` and `{o, b, c}` in `E2` separated by the line `o → m`
(`0 < det2 o a m`, `0 ≤ det2 o m b`, `0 < det2 o m c`) have disjoint open interiors! -/
private lemma disjoint_interior_fan_tris_2D {o a m b c : E2}
    (h1 : 0 < det2 o a m) (h2 : 0 ≤ det2 o m b) (h3 : 0 < det2 o m c) :
    interior (convexHull ℝ ({o, a, m} : Set E2)) ∩
      interior (convexHull ℝ ({o, b, c} : Set E2)) = ∅ := by
  ext z
  simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false]
  rintro ⟨hz1, hz2⟩
  set v : E2 := rot90E2 (m - o)
  have hL_eq : ∀ x : E2, inner ℝ v (x - o) = det2 o m x := by
    intro x; rw [e2_inner]; unfold det2 v rot90E2
    simp only [PiLp.sub_apply]; ring
  have hv_ne : v ≠ 0 := by
    intro h0
    have hmo : m - o = 0 := by
      apply e2_ext
      · have := congrArg (fun w : E2 => w 1) h0
        simp only [v, rot90E2, PiLp.zero_apply, PiLp.sub_apply] at this
        simp only [PiLp.sub_apply, PiLp.zero_apply]; exact this
      · have := congrArg (fun w : E2 => w 0) h0
        simp only [v, rot90E2, PiLp.zero_apply, PiLp.sub_apply] at this
        simp only [PiLp.sub_apply, PiLp.zero_apply]; linarith
    have hm : m = o := sub_eq_zero.mp hmo
    rw [hm] at h1; unfold det2 at h1; simp at h1
  have hconv_le : ∀ x ∈ convexHull ℝ ({o, a, m} : Set E2), inner ℝ v (x - o) ≤ 0 := by
    have hsub : convexHull ℝ ({o, a, m} : Set E2) ⊆ {x : E2 | inner ℝ v (x - o) ≤ 0} := by
      refine convexHull_min ?_ ?_
      · intro x hx
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
        simp only [Set.mem_ofPred_eq, hL_eq]
        rcases hx with hxo | hxa | hxm
        · rw [hxo]; unfold det2; simp
        · rw [hxa]; have : det2 o m a = -det2 o a m := by unfold det2; ring
          linarith
        · rw [hxm]; unfold det2; linarith
      · intro x hx y hy α β hα hβ hαβ
        simp only [Set.mem_ofPred_eq] at hx hy ⊢
        have hsub' : α • x + β • y - o = α • (x - o) + β • (y - o) := by
          calc α • x + β • y - o = α • x + β • y - (α + β) • o := by rw [hαβ, one_smul]
            _ = α • (x - o) + β • (y - o) := by rw [add_smul, smul_sub, smul_sub]; abel
        rw [hsub', inner_add_right, real_inner_smul_right, real_inner_smul_right]
        nlinarith
    exact fun x hx => hsub hx
  have hconv_ge : ∀ x ∈ convexHull ℝ ({o, b, c} : Set E2), 0 ≤ inner ℝ v (x - o) := by
    have hsub : convexHull ℝ ({o, b, c} : Set E2) ⊆ {x : E2 | 0 ≤ inner ℝ v (x - o)} := by
      refine convexHull_min ?_ ?_
      · intro x hx
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
        simp only [Set.mem_ofPred_eq, hL_eq]
        rcases hx with rfl | rfl | rfl
        · unfold det2; simp
        · exact h2
        · exact h3.le
      · intro x hx y hy α β hα hβ hαβ
        simp only [Set.mem_ofPred_eq] at hx hy ⊢
        have hsub' : α • x + β • y - o = α • (x - o) + β • (y - o) := by
          calc α • x + β • y - o = α • x + β • y - (α + β) • o := by rw [hαβ, one_smul]
            _ = α • (x - o) + β • (y - o) := by rw [add_smul, smul_sub, smul_sub]; abel
        rw [hsub', inner_add_right, real_inner_smul_right, real_inner_smul_right]
        nlinarith
    exact fun x hx => hsub hx
  have hz_ge : 0 ≤ inner ℝ v (z - o) := hconv_ge z (interior_subset hz2)
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior z hz1
  set y := z + (ε / (2 * ‖v‖)) • v
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
  have hy_ball : y ∈ Metric.ball z ε := by
    rw [Metric.mem_ball, dist_eq_norm, show y - z = (ε / (2 * ‖v‖)) • v by simp [y],
      norm_smul, Real.norm_of_nonneg (by positivity)]
    have : ε / (2 * ‖v‖) * ‖v‖ = ε / 2 := by field_simp
    linarith
  have hy_le : inner ℝ v (y - o) ≤ 0 := hconv_le y (interior_subset (hball hy_ball))
  have hy_gt : 0 < inner ℝ v (y - o) := by
    have hsub' : y - o = (z - o) + (ε / (2 * ‖v‖)) • v := by dsimp [y]; abel
    rw [hsub', inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
    have : 0 < ε / (2 * ‖v‖) * ‖v‖ ^ 2 := by positivity
    linarith
  linarith

/-- Check if two `List (Fin n)` have the same elements. -/
@[expose] def samePolyFin {n : ℕ} (P Q : List (Fin n)) : Bool :=
  P.all (Q.contains ·) && Q.all (P.contains ·)

/-- Check if an undirected edge `(u, v)` appears in `es`. -/
@[expose] def inUndirEdges {n : ℕ} (es : List (Fin n × Fin n)) (u v : Fin n) : Bool :=
  es.any fun e => (e.1 == u && e.2 == v) || (e.1 == v && e.2 == u)

/-- Pure-kernel combinatorial validity check for a fan-triangulated polygonal cap
`(C, capPolys, owner, flatEdges)`:
1. `capPolys` nonempty, each `3 ≤ P.length ∧ P.Nodup`, pairwise distinct vertex sets.
2. Every triangle `i : C.FaceIdx` is a fan triangle `(P[0], P[a], P[a+1])` of `P = capPolys[owner i]`.
3. `owner (C.face1 k) == owner (C.face2 k)` iff `C.intEdges[k] ∈ flatEdges` (undirected), and every
   `e ∈ flatEdges` appears in `C.intEdges`.
4. `#flatEdgesInC + capPolys.length = C.faces.length`.
5. Consecutive fan triangles of every polygon `P` are adjacent across a flat edge in `C.intEdges`.
6. Any two distinct polygons share `≤ 2` vertices, and if they share `2` vertices `{u, v}` then
   there is a cross-polygon edge `k : C.EdgeIdx` connecting them on `{u, v}`! -/
@[expose] def checkPolygonalCapComb (C : CapComplex)
    (capPolys : List (List (Fin C.n)))
    (owner : C.FaceIdx → Fin capPolys.length)
    (flatEdges : List (Fin C.n × Fin C.n)) : Bool :=
  let m := capPolys.length
  let polysOk := decide (0 < m) && (List.finRange m).all fun p =>
    let P := capPolys[p]
    decide (3 ≤ P.length) && listNodup P
  let distOk := (List.finRange m).all fun p =>
    (List.finRange m).all fun q =>
      if p.val < q.val then !samePolyFin capPolys[p] capPolys[q] else true
  let fanOk := (List.finRange C.faces.length).all fun fi =>
    let P := capPolys[owner fi]
    (List.range P.length).any fun j =>
      if h : 1 ≤ j ∧ j + 1 < P.length then
        isCyclicTriple C.faces[fi] (P[0]'(by omega)) (P[j]'(by omega)) (P[j + 1]'h.2)
      else false
  let flatIffOk := (List.finRange C.intEdges.length).all fun k =>
    let e := C.intEdges[k]
    (owner (C.face1 k) == owner (C.face2 k)) == inUndirEdges flatEdges e.1 e.2
  let flatSubOk := flatEdges.all fun e => inUndirEdges C.intEdges e.1 e.2
  let flatCountOk :=
    (((List.finRange C.intEdges.length).filter fun k =>
        owner (C.face1 k) == owner (C.face2 k)).length + m == C.faces.length)
  let intraConnOk := (List.finRange m).all fun p =>
    let P := capPolys[p]
    (List.range P.length).all fun j =>
      if h : 1 ≤ j ∧ j + 2 < P.length then
        let v0 := P[0]'(by omega)
        let vj := P[j]'(by omega)
        let vj1 := P[j + 1]'(by omega)
        let vj2 := P[j + 2]'h.2
        (List.finRange C.intEdges.length).any fun k =>
          (owner (C.face1 k) == p) && (owner (C.face2 k) == p) &&
          ((isCyclicTriple C.faces[C.face1 k] v0 vj vj1 &&
            isCyclicTriple C.faces[C.face2 k] v0 vj1 vj2) ||
           (isCyclicTriple C.faces[C.face2 k] v0 vj vj1 &&
            isCyclicTriple C.faces[C.face1 k] v0 vj1 vj2))
      else true
  let interOk := (List.finRange m).all fun p =>
    (List.finRange m).all fun q =>
      if p == q then true
      else
        let common := capPolys[p].filter fun v => capPolys[q].contains v
        decide (common.length ≤ 2) &&
        (if hc : common.length = 2 then
          let u := common[0]'(by omega)
          let v := common[1]'(by omega)
          (List.finRange C.intEdges.length).any fun k =>
            (((owner (C.face1 k) == p && owner (C.face2 k) == q) ||
              (owner (C.face1 k) == q && owner (C.face2 k) == p)) &&
             ((C.intEdges[k].1 == u && C.intEdges[k].2 == v) ||
              (C.intEdges[k].1 == v && C.intEdges[k].2 == u)))
         else true)
  polysOk && distOk && fanOk && flatIffOk && flatSubOk && flatCountOk && intraConnOk && interOk

/-- Geometric validity hypothesis on a cap's polygons under `pts : Fin C.n → E3`:
every polygon `P = capPolys[p]` lies in a plane with normal `n ≠ 0` and has strictly positive
signed area on every fan triple `(P[0], P[a], P[b])` (`1 ≤ a < b < P.length`). -/
@[expose] def CapPolysPlanarConvex {n : ℕ} (pts : Fin n → E3) (capPolys : List (List (Fin n))) : Prop :=
  ∀ (p : Fin capPolys.length) (h3 : 3 ≤ capPolys[p].length),
    ∃ n : E3, n ≠ 0 ∧
      (∀ v ∈ capPolys[p], inner ℝ n (pts v - pts (capPolys[p][0]'(by omega))) = 0) ∧
      (∀ a b : ℕ, 1 ≤ a → (hab : a < b) → (hb : b < capPolys[p].length) →
        (0 : ℝ) < inner ℝ n (crossR (pts (capPolys[p][a]'(lt_trans hab hb)) - pts (capPolys[p][0]'(by omega)))
                                    (pts (capPolys[p][b]'hb) - pts (capPolys[p][0]'(by omega)))))

set_option maxHeartbeats 800000 in
/-- **Master Polygonal-to-Triangulated Lift (`triDevOfPoly`):**
Given a polygonal `IsNet` `φ` on `capPolyFinsets pts capPolys`, constructs a triangulated
non-overlapping development `ψ` on `C.faceFinsets pts` together with a rim-rooted spanning forest
`par` and hinged dual spanning tree `T` that **never cuts any edge in `flatEdges`**! -/
theorem triDevOfPoly (C : CapComplex) (pts : Fin C.n → E3)
    (capPolys : List (List (Fin C.n)))
    (owner : C.FaceIdx → Fin capPolys.length)
    (flatEdges : List (Fin C.n × Fin C.n))
    (hpts : Function.Injective pts)
    (hface_inj : Function.Injective (C.faceFinset pts))
    (hcomb : checkPolygonalCapComb C capPolys owner flatEdges = true)
    (hgeom : CapPolysPlanarConvex pts capPolys)
    (φ : Finset E3 → E3 → E2)
    (hnet : IsNet (capPolyFinsets pts capPolys) φ) :
    ∃ (ψ : Finset E3 → E3 → E2) (par : Fin C.n → Fin C.n) (T : Finset C.EdgeIdx),
      IsDevelopment (C.faceFinsets pts) ψ ∧
      ¬ Overlaps (C.faceFinsets pts) ψ ∧
      C.IsRimForest par ∧
      C.dualGraph.IsAcyclic T ∧
      C.dualGraph.Connected T ∧
      T.card + 1 = C.faces.length ∧
      (∀ k ∈ T, Hinged ψ (C.faceFinset pts (C.face1 k)) (C.faceFinset pts (C.face2 k))) ∧
      (∀ k : C.EdgeIdx,
        k ∉ T ↔ par C.intEdges[k].1 = C.intEdges[k].2 ∨ par C.intEdges[k].2 = C.intEdges[k].1) ∧
      (∀ e ∈ flatEdges, par e.1 ≠ e.2 ∧ par e.2 ≠ e.1) := by
  classical
  rcases hnet with ⟨hdevφ, hconnφ, hnoφ⟩
  -- Unpack `hcomb`
  unfold checkPolygonalCapComb at hcomb
  dsimp only at hcomb
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, beq_iff_eq] at hcomb
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hm_pos, hpolysOk⟩, hdistOk⟩, hfanOk⟩, hflatIffOk⟩, hflatSubOk⟩, hflatCountOk⟩,
    hintraConnOk⟩, hinterOk⟩ := hcomb
  have hpoly_len : ∀ p : Fin capPolys.length, 3 ≤ capPolys[p].length := fun p =>
    (hpolysOk p (List.mem_finRange p)).1
  have hpoly_nd : ∀ p : Fin capPolys.length, capPolys[p].Nodup := fun p =>
    nodup_of_listNodup (hpolysOk p (List.mem_finRange p)).2
  have hpoly_inj : Function.Injective (fun p : Fin capPolys.length => capPolyFinset pts capPolys[p]) := by
    intro p q hEq
    dsimp only at hEq
    by_contra hne
    have hsame : samePolyFin capPolys[p] capPolys[q] = true := by
      unfold samePolyFin
      simp only [Bool.and_eq_true, List.all_eq_true]
      refine ⟨fun v hv => List.contains_iff_mem.mpr ?_, fun v hv => List.contains_iff_mem.mpr ?_⟩
      · have h1 := (mem_capPolyFinset_iff hpts capPolys[p] v).mpr hv
        rw [hEq] at h1; exact (mem_capPolyFinset_iff hpts capPolys[q] v).mp h1
      · have h1 := (mem_capPolyFinset_iff hpts capPolys[q] v).mpr hv
        rw [← hEq] at h1; exact (mem_capPolyFinset_iff hpts capPolys[p] v).mp h1
    rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt | hlt
    · have hd := hdistOk p (List.mem_finRange p) q (List.mem_finRange q)
      simp only [hlt, ↓reduceIte, Bool.not_eq_true'] at hd
      rw [hsame] at hd; cases hd
    · have hd := hdistOk q (List.mem_finRange q) p (List.mem_finRange p)
      simp only [hlt, ↓reduceIte, Bool.not_eq_true'] at hd
      have hsame' : samePolyFin capPolys[q] capPolys[p] = true := by
        unfold samePolyFin at hsame ⊢; simp only [Bool.and_eq_true] at hsame ⊢; exact ⟨hsame.2, hsame.1⟩
      rw [hsame'] at hd; cases hd
  have hfan_idx : ∀ fi : C.FaceIdx,
      ∃ j : ℕ, ∃ h : 1 ≤ j ∧ j + 1 < capPolys[owner fi].length,
        isCyclicTriple C.faces[fi] (capPolys[owner fi][0]'(by omega))
          (capPolys[owner fi][j]'(by omega)) (capPolys[owner fi][j + 1]'h.2) = true := by
    intro fi
    have h := List.any_eq_true.mp (hfanOk fi (List.mem_finRange fi))
    obtain ⟨j, _, hj⟩ := h
    split_ifs at hj with hcond
    · exact ⟨j, hcond, hj⟩
  have hface_sub_owner : ∀ fi : C.FaceIdx,
      C.faceFinset pts fi ⊆ capPolyFinset pts capPolys[owner fi] := by
    intro fi
    obtain ⟨j, hj, hcyc⟩ := hfan_idx fi
    have h3 : C.faceFinset pts fi =
        {pts (capPolys[owner fi][0]'(by omega)),
         pts (capPolys[owner fi][j]'(by omega)),
         pts (capPolys[owner fi][j + 1]'hj.2)} :=
      face3_eq_of_isCyclicTriple pts hcyc
    rw [h3]
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;>
      exact (mem_capPolyFinset_iff hpts _ _).mpr (List.getElem_mem _)
  -- Define lifted triangulated development `ψ`.
  let ψ : Finset E3 → E3 → E2 := fun T q =>
    if h : ∃ fi : C.FaceIdx, C.faceFinset pts fi = T then
      φ (capPolyFinset pts capPolys[owner h.choose]) q
    else 0
  have hψ_eq : ∀ fi : C.FaceIdx,
      ψ (C.faceFinset pts fi) = φ (capPolyFinset pts capPolys[owner fi]) := by
    intro fi
    funext q
    have hex : ∃ fj : C.FaceIdx, C.faceFinset pts fj = C.faceFinset pts fi := ⟨fi, rfl⟩
    dsimp only [ψ]
    rw [dite_eq_left_of_eq_true (eq_true hex)]
    have heq : hex.choose = fi := hface_inj hex.choose_spec
    exact congrArg (fun k => φ (capPolyFinset pts capPolys[owner k]) q) heq
  have hdevψ : IsDevelopment (C.faceFinsets pts) ψ := by
    intro T hT x hx y hy
    obtain ⟨fi, _, rfl⟩ := Finset.mem_image.mp hT
    rw [hψ_eq fi]
    have hPmem : capPolyFinset pts capPolys[owner fi] ∈ capPolyFinsets pts capPolys :=
      List.mem_toFinset.mpr (List.mem_map_of_mem (List.getElem_mem _))
    exact hdevφ _ hPmem x (hface_sub_owner fi hx) y (hface_sub_owner fi hy)
  -- Prove `¬ Overlaps (C.faceFinsets pts) ψ`!
  have hnoψ : ¬ Overlaps (C.faceFinsets pts) ψ := by
    rintro ⟨T₁, hT₁, T₂, hT₂, hneT, x, hx1, hx2⟩
    obtain ⟨fi, _, rfl⟩ := Finset.mem_image.mp hT₁
    obtain ⟨fj, _, rfl⟩ := Finset.mem_image.mp hT₂
    have hne_ij : fi ≠ fj := fun h => hneT (congrArg _ h)
    by_cases hown : owner fi = owner fj
    · -- Same polygon `p`: distinct fan triangles of `P = capPolys[p]` have disjoint interiors!
      let p := owner fi
      have hown_j : owner fj = p := hown.symm
      let P := capPolys[p]
      have hPlen : P.length = capPolys[owner fi].length := rfl
      have hPlen' : P.length = capPolys[p].length := rfl
      have hP3 : 3 ≤ P.length := hpoly_len p
      obtain ⟨a, ha, hcyc_i⟩ := hfan_idx fi
      obtain ⟨b, hb', hcyc_j'⟩ := hfan_idx fj
      have hPj_eq : capPolys[owner fj] = P := congrArg (fun q : Fin capPolys.length => capPolys[q]) hown_j
      have hb : 1 ≤ b ∧ b + 1 < P.length := by rw [← hPj_eq]; exact hb'
      have hcyc_j : isCyclicTriple C.faces[fj] (P[0]'(by omega)) (P[b]'(by omega)) (P[b + 1]'hb.2) = true := by
        convert hcyc_j' using 2 <;> simp [hPj_eq]
      have hTi : C.faceFinset pts fi =
          {pts (P[0]'(by omega)), pts (P[a]'(by omega)), pts (P[a + 1]'ha.2)} :=
        face3_eq_of_isCyclicTriple pts hcyc_i
      have hTj : C.faceFinset pts fj =
          {pts (P[0]'(by omega)), pts (P[b]'(by omega)), pts (P[b + 1]'hb.2)} :=
        face3_eq_of_isCyclicTriple pts hcyc_j
      have hab_ne : a ≠ b := by
        intro hEq; subst hEq
        exact hneT (hTi.trans hTj.symm)
      obtain ⟨n, hn_ne, hcoplP, hposP⟩ := hgeom p hP3
      set p0 := pts (P[0]'(by omega))
      set p1 := pts (P[1]'(by omega))
      set p2 := pts (P[2]'(by omega))
      have hPmem : capPolyFinset pts P ∈ capPolyFinsets pts capPolys :=
        List.mem_toFinset.mpr (List.mem_map_of_mem (List.getElem_mem p.isLt))
      have hp0S : p0 ∈ (capPolyFinset pts P : Set E3) :=
        Finset.mem_coe.mpr ((mem_capPolyFinset_iff hpts P _).mpr (List.getElem_mem _))
      have hp1S : p1 ∈ (capPolyFinset pts P : Set E3) :=
        Finset.mem_coe.mpr ((mem_capPolyFinset_iff hpts P _).mpr (List.getElem_mem _))
      have hp2S : p2 ∈ (capPolyFinset pts P : Set E3) :=
        Finset.mem_coe.mpr ((mem_capPolyFinset_iff hpts P _).mpr (List.getElem_mem _))
      have hcoplS : ∀ z ∈ (capPolyFinset pts P : Set E3), inner ℝ n (z - p0) = 0 := by
        intro z hz
        rw [Finset.mem_coe] at hz
        unfold capPolyFinset at hz; rw [List.mem_toFinset, List.mem_map] at hz
        obtain ⟨v, hv, rfl⟩ := hz
        exact hcoplP v hv
      obtain ⟨Ψ, hΨ⟩ := exists_affineIsometry_on_planar hp0S hp1S hp2S hn_ne
        (hposP 1 2 le_rfl (by omega) (by omega)) hcoplS
        (fun u hu v hv => hdevφ _ hPmem u (Finset.mem_coe.mp hu) v (Finset.mem_coe.mp hv))
      set g := placePlane 0 (mkE2 ‖p1 - p0‖ 0) p0 p1 n
      have hp01 : p0 ≠ p1 := by
        intro h; have := hposP 1 2 le_rfl (by omega) (by omega)
        change 0 < inner ℝ n (crossR (p1 - p0) (p2 - p0)) at this
        rw [h, sub_self] at this
        have hcr0 : crossR (0 : E3) (p2 - p1) = 0 := by
          rw [E3_ext_iff]; refine ⟨?_, ?_, ?_⟩ <;> simp [crossR_zero, crossR_one, crossR_two]
        rw [hcr0, inner_zero_right] at this; exact lt_irrefl 0 this
      have hdet_g : ∀ u v : ℕ, 1 ≤ u → (huv : u < v) → (hv : v < P.length) →
          0 < det2 (g p0) (g (pts (P[u]'(lt_trans huv hv)))) (g (pts (P[v]'hv))) := by
        intro u v hu huv hv
        dsimp only [g]
        rw [det2_placePlane_std hp01 hn_ne (hcoplP _ (List.getElem_mem _))]
        exact mul_pos (inv_pos.mpr (norm_pos_iff.mpr hn_ne)) (hposP u v hu huv hv)
      -- Transfer `hx1, hx2` back through `Ψ⁻¹` to `g`!
      have htile_eq : ∀ (fk : C.FaceIdx), owner fk = p →
          tile ψ (C.faceFinset pts fk) = Ψ.toHomeomorph '' convexHull ℝ (g '' (C.faceFinset pts fk : Set E3)) := by
        intro fk hfk
        have hPk : capPolys[owner fk] = P := congrArg (fun q : Fin capPolys.length => capPolys[q]) hfk
        unfold tile
        rw [hψ_eq fk, hPk]
        have himg : φ (capPolyFinset pts P) '' (C.faceFinset pts fk : Set E3) =
            Ψ.toAffineMap '' (g '' (C.faceFinset pts fk : Set E3)) := by
          ext w
          simp only [Set.mem_image]
          constructor
          · rintro ⟨z, hz, rfl⟩
            have hzP : z ∈ (capPolyFinset pts P : Set E3) :=
              Finset.mem_coe.mpr (hPk ▸ hface_sub_owner fk (Finset.mem_coe.mp hz))
            exact ⟨g z, ⟨z, hz, rfl⟩, (hΨ z hzP).symm⟩
          · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
            have hzP : z ∈ (capPolyFinset pts P : Set E3) :=
              Finset.mem_coe.mpr (hPk ▸ hface_sub_owner fk (Finset.mem_coe.mp hz))
            exact ⟨z, hz, hΨ z hzP⟩
        rw [himg, ← AffineMap.image_convexHull]; rfl
      rw [htile_eq fi rfl, ← Ψ.toHomeomorph.image_interior] at hx1
      rw [htile_eq fj hown_j, ← Ψ.toHomeomorph.image_interior] at hx2
      obtain ⟨y1, hy1, hEq1⟩ := hx1
      obtain ⟨y2, hy2, hEq2⟩ := hx2
      have hy_eq : y1 = y2 := Ψ.injective (hEq1.trans hEq2.symm)
      subst hy_eq
      rw [hTi, Finset.coe_insert, Finset.coe_insert, Finset.coe_singleton,
        Set.image_insert_eq, Set.image_insert_eq, Set.image_singleton] at hy1
      rw [hTj, Finset.coe_insert, Finset.coe_insert, Finset.coe_singleton,
        Set.image_insert_eq, Set.image_insert_eq, Set.image_singleton] at hy2
      have ha_lt : a < P.length := by omega
      have hb_lt : b < P.length := by omega
      rcases lt_or_gt_of_ne hab_ne with hlt | hlt
      · have hdisj := @disjoint_interior_fan_tris_2D
          (g p0) (g (pts (P[a]'ha_lt))) (g (pts (P[a + 1]'ha.2)))
          (g (pts (P[b]'hb_lt))) (g (pts (P[b + 1]'hb.2)))
          (hdet_g a (a + 1) ha.1 (by omega) ha.2)
          (by
            rcases Nat.eq_or_lt_of_le (show a + 1 ≤ b by omega) with heq | hlt'
            · have hpeq : P[b]'hb_lt = P[a + 1]'ha.2 := by congr 1; exact heq.symm
              rw [hpeq]; unfold det2; linarith
            · exact (hdet_g (a + 1) b (by omega) hlt' hb_lt).le)
          (hdet_g (a + 1) (b + 1) (by omega) (by omega) hb.2)
        have hm : y1 ∈ (∅ : Set E2) := hdisj ▸ ⟨hy1, hy2⟩
        exact hm
      · have hdisj := @disjoint_interior_fan_tris_2D
          (g p0) (g (pts (P[b]'hb_lt))) (g (pts (P[b + 1]'hb.2)))
          (g (pts (P[a]'ha_lt))) (g (pts (P[a + 1]'ha.2)))
          (hdet_g b (b + 1) hb.1 (by omega) hb.2)
          (by
            rcases Nat.eq_or_lt_of_le (show b + 1 ≤ a by omega) with heq | hlt'
            · have hpeq : P[a]'ha_lt = P[b + 1]'hb.2 := by congr 1; exact heq.symm
              rw [hpeq]; unfold det2; linarith
            · exact (hdet_g (b + 1) a (by omega) hlt' ha_lt).le)
          (hdet_g (b + 1) (a + 1) (by omega) (by omega) ha.2)
        have hm : y1 ∈ (∅ : Set E2) := hdisj ▸ ⟨hy2, hy1⟩
        exact hm
    · -- Different polygons `owner fi ≠ owner fj`: contradicts `hnoφ`!
      apply hnoφ
      refine ⟨capPolyFinset pts capPolys[owner fi],
        List.mem_toFinset.mpr (List.mem_map_of_mem (List.getElem_mem _)),
        capPolyFinset pts capPolys[owner fj],
        List.mem_toFinset.mpr (List.mem_map_of_mem (List.getElem_mem _)),
        fun h => hown (hpoly_inj h), x, ?_, ?_⟩
      · have hsub : tile ψ (C.faceFinset pts fi) ⊆ tile φ (capPolyFinset pts capPolys[owner fi]) := by
          unfold tile; rw [hψ_eq fi]
          exact convexHull_mono (Set.image_mono (Finset.coe_subset.mpr (hface_sub_owner fi)))
        exact interior_mono hsub hx1
      · have hsub : tile ψ (C.faceFinset pts fj) ⊆ tile φ (capPolyFinset pts capPolys[owner fj]) := by
          unfold tile; rw [hψ_eq fj]
          exact convexHull_mono (Set.image_mono (Finset.coe_subset.mpr (hface_sub_owner fj)))
        exact interior_mono hsub hx2
  -- Step 3: Build a flat-edge-preserving dual spanning tree `H = T_flat ∪ T_poly`!
  let CrossEdge := {k : C.EdgeIdx // owner (C.face1 k) ≠ owner (C.face2 k)}
  let Gpoly : FinGraph (Fin capPolys.length) CrossEdge :=
    { endpts := fun k => (owner (C.face1 k.1), owner (C.face2 k.1))
      loopless := fun k => k.2 }
  let Hcross : Finset CrossEdge := Finset.univ.filter fun k =>
    Hinged φ (capPolyFinset pts capPolys[owner (C.face1 k.1)])
             (capPolyFinset pts capPolys[owner (C.face2 k.1)])
  have hGpoly_conn : Gpoly.Connected Hcross := by
    intro p q
    have hp_mem : capPolyFinset pts capPolys[p] ∈ capPolyFinsets pts capPolys :=
      List.mem_toFinset.mpr (List.mem_map_of_mem (List.getElem_mem p.isLt))
    have hq_mem : capPolyFinset pts capPolys[q] ∈ capPolyFinsets pts capPolys :=
      List.mem_toFinset.mpr (List.mem_map_of_mem (List.getElem_mem q.isLt))
    have hpath := hconnφ _ hp_mem _ hq_mem
    have hpull : ∀ A B, Relation.ReflTransGen
        (fun X Y => X ∈ capPolyFinsets pts capPolys ∧ Y ∈ capPolyFinsets pts capPolys ∧ Hinged φ X Y) A B →
        ∀ a b : Fin capPolys.length, A = capPolyFinset pts capPolys[a] → B = capPolyFinset pts capPolys[b] →
        Gpoly.Reachable Hcross a b := by
      intro A B h
      induction h with
      | refl =>
        intro a b ha hb
        have : a = b := hpoly_inj (ha.symm.trans hb)
        subst this; exact Gpoly.reachable_refl Hcross a
      | @tail X Y _ hXY ih =>
        intro a b ha hb
        have hXm := hXY.1
        unfold capPolyFinsets at hXm; rw [List.mem_toFinset, List.mem_map] at hXm
        obtain ⟨PX, hPX, hXeq⟩ := hXm
        obtain ⟨xi, hxi, rfl⟩ := List.mem_iff_getElem.mp hPX
        have hax := ih a ⟨xi, hxi⟩ ha hXeq.symm
        by_cases hxb_eq : (⟨xi, hxi⟩ : Fin capPolys.length) = b
        · rwa [hxb_eq] at hax
        · -- `Hinged φ X Y` gives two distinct shared vertices in `capPolys[xi] ∩ capPolys[b]`!
          rcases hXY.2.2 with ⟨u3, v3, huv3, huX, hvX, huY, hvY, _, _⟩
          rw [← hXeq] at huX hvX; rw [hb] at huY hvY
          have hget : ∀ z, z ∈ capPolyFinset pts capPolys[xi] → z ∈ capPolyFinset pts capPolys[b] →
              ∃ w : Fin C.n, pts w = z ∧ w ∈ capPolys[xi] ∧ w ∈ capPolys[b] := by
            intro z hz1 hz2
            unfold capPolyFinset at hz1; rw [List.mem_toFinset, List.mem_map] at hz1
            obtain ⟨w, hw1, rfl⟩ := hz1
            exact ⟨w, rfl, hw1, (mem_capPolyFinset_iff hpts _ w).mp hz2⟩
          obtain ⟨wu, rfl, hwu1, hwu2⟩ := hget u3 huX huY
          obtain ⟨wv, rfl, hwv1, hwv2⟩ := hget v3 hvX hvY
          have hwne : wu ≠ wv := fun h => huv3 (congrArg pts h)
          set common := capPolys[xi].filter fun v => capPolys[b].contains v
          have hwu_c : wu ∈ common := List.mem_filter.mpr ⟨hwu1, List.contains_iff_mem.mpr hwu2⟩
          have hwv_c : wv ∈ common := List.mem_filter.mpr ⟨hwv1, List.contains_iff_mem.mpr hwv2⟩
          have hnd_c : common.Nodup := (hpoly_nd ⟨xi, hxi⟩).filter _
          have hlen_ge2 : 2 ≤ common.length := by
            rw [← List.toFinset_card_of_nodup hnd_c]
            have hsub : ({wu, wv} : Finset (Fin C.n)) ⊆ common.toFinset := by
              intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz with rfl | rfl <;> exact List.mem_toFinset.mpr (by assumption)
            have hcard2 : ({wu, wv} : Finset (Fin C.n)).card = 2 := Finset.card_pair hwne
            linarith [Finset.card_le_card hsub]
          have hint := hinterOk ⟨xi, hxi⟩ (List.mem_finRange _) b (List.mem_finRange _)
          simp only [hxb_eq, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hint
          have hlen_le2 : common.length ≤ 2 := hint.1
          have hlen2 : common.length = 2 := by omega
          have hex_k := hint.2
          change (if hc : common.length = 2 then _ else true) = true at hex_k
          simp only [hlen2, ↓reduceDIte] at hex_k
          obtain ⟨k, _, hk_cond⟩ := List.any_eq_true.mp hex_k
          simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hk_cond
          have hk_ne : owner (C.face1 k) ≠ owner (C.face2 k) := by
            rcases hk_cond.1 with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · rw [h1, h2]; exact hxb_eq
            · rw [h1, h2]; exact Ne.symm hxb_eq
          have hk_in : (⟨k, hk_ne⟩ : CrossEdge) ∈ Hcross := by
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            rcases hk_cond.1 with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · have h1' : capPolys[owner (C.face1 k)] = capPolys[xi] :=
                congrArg (fun q : Fin capPolys.length => capPolys[q]) h1
              have h2' : capPolys[owner (C.face2 k)] = capPolys[b] :=
                congrArg (fun q : Fin capPolys.length => capPolys[q]) h2
              dsimp only; rw [h1', h2', hXeq, ← hb]; exact hXY.2.2
            · have h1' : capPolys[owner (C.face1 k)] = capPolys[b] :=
                congrArg (fun q : Fin capPolys.length => capPolys[q]) h1
              have h2' : capPolys[owner (C.face2 k)] = capPolys[xi] :=
                congrArg (fun q : Fin capPolys.length => capPolys[q]) h2
              dsimp only; rw [h1', h2', hXeq, ← hb]; exact hinged_symm φ hXY.2.2
          have hstep : Gpoly.adj Hcross ⟨xi, hxi⟩ b := by
            refine ⟨⟨k, hk_ne⟩, hk_in, ?_⟩
            rcases hk_cond.1 with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact Or.inl (Prod.ext h1 h2)
            · exact Or.inr (Prod.ext h1 h2)
          exact Relation.ReflTransGen.tail hax hstep
    exact hpull _ _ hpath p q rfl rfl
  have : Nonempty (Fin capPolys.length) := ⟨⟨0, hm_pos⟩⟩
  obtain ⟨Tpoly, hTpoly_sub, _, hTpoly_conn, hTpoly_card⟩ :=
    Gpoly.exists_spanningTree Hcross hGpoly_conn
  let Tflat : Finset C.EdgeIdx := Finset.univ.filter fun k => owner (C.face1 k) = owner (C.face2 k)
  let H : Finset C.EdgeIdx := Tflat ∪ Tpoly.image Subtype.val
  have hdisj_FT : Disjoint Tflat (Tpoly.image Subtype.val) := by
    rw [Finset.disjoint_left]
    intro k hkF hkP
    obtain ⟨⟨k', hk'ne⟩, _, rfl⟩ := Finset.mem_image.mp hkP
    exact hk'ne (Finset.mem_filter.mp hkF).2
  have hTflat_card : Tflat.card + capPolys.length = C.faces.length := by
    have hcard_eq : Tflat.card =
        ((List.finRange C.intEdges.length).filter fun k => owner (C.face1 k) == owner (C.face2 k)).length := by
      have hnd : ((List.finRange C.intEdges.length).filter fun k =>
          owner (C.face1 k) == owner (C.face2 k)).Nodup := (List.nodup_finRange _).filter _
      rw [← List.toFinset_card_of_nodup hnd]
      congr 1; ext k; simp [Tflat]
    rw [hcard_eq]; exact hflatCountOk
  have hH_card : H.card + 1 = C.faces.length := by
    rw [Finset.card_union_of_disjoint hdisj_FT, Finset.card_image_of_injective _ Subtype.val_injective]
    have hcard_p : Fintype.card (Fin capPolys.length) = capPolys.length := Fintype.card_fin _
    rw [hcard_p] at hTpoly_card
    omega
  -- Prove intra-polygon reachability in `Tflat`!
  have hintra_reach : ∀ (fi fj : C.FaceIdx), owner fi = owner fj →
      C.dualGraph.Reachable Tflat fi fj := by
    intro fi fj hown
    set p := owner fi
    have hown_j : owner fj = p := hown.symm
    set P := capPolys[p]
    have hP3 : 3 ≤ P.length := hpoly_len p
    obtain ⟨a, ha, hcyc_i⟩ := hfan_idx fi
    obtain ⟨b, hb', hcyc_j'⟩ := hfan_idx fj
    have hPj_eq : capPolys[owner fj] = P := congrArg (fun q : Fin capPolys.length => capPolys[q]) hown_j
    have hb : 1 ≤ b ∧ b + 1 < P.length := by rw [← hPj_eq]; exact hb'
    have hcyc_j : isCyclicTriple C.faces[fj] (P[0]'(by omega)) (P[b]'(by omega)) (P[b + 1]'hb.2) = true := by
      convert hcyc_j' using 2 <;> simp [hPj_eq]
    -- Prove by induction on `d` that whenever `a ≤ b` and `b - a = d`, `fi` reaches `fj` in `Tflat`.
    have hle_reach : ∀ (d : ℕ) (f1 f2 : C.FaceIdx) (u v : ℕ)
        (hu : 1 ≤ u ∧ u + 1 < P.length) (hv : 1 ≤ v ∧ v + 1 < P.length),
        owner f1 = p → owner f2 = p →
        isCyclicTriple C.faces[f1] (P[0]'(by omega)) (P[u]'(by omega)) (P[u + 1]'hu.2) = true →
        isCyclicTriple C.faces[f2] (P[0]'(by omega)) (P[v]'(by omega)) (P[v + 1]'hv.2) = true →
        u ≤ v → v - u = d → C.dualGraph.Reachable Tflat f1 f2 := by
      intro d
      induction d with
      | zero =>
        intro f1 f2 u v hu hv _ _ hc1 hc2 huv hd
        have huv_eq : u = v := by omega
        subst huv_eq
        have hfeq : C.faceFinset pts f1 = C.faceFinset pts f2 :=
          (face3_eq_of_isCyclicTriple pts hc1).trans (face3_eq_of_isCyclicTriple pts hc2).symm
        rw [hface_inj hfeq]; exact C.dualGraph.reachable_refl Tflat f2
      | succ d ih =>
        intro f1 f2 u v hu hv h1p h2p hc1 hc2 huv hd
        have hu2 : u + 2 < P.length := by omega
        have hu_lt : u < P.length := by omega
        have hk_ex := hintraConnOk p (List.mem_finRange p) u (List.mem_range.mpr hu_lt)
        have hu2' : 1 ≤ u ∧ u + 2 < capPolys[p].length := ⟨hu.1, hu2⟩
        rw [dite_eq_left_of_eq_true (eq_true hu2')] at hk_ex
        obtain ⟨k, _, hk_c⟩ := List.any_eq_true.mp hk_ex
        simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hk_c
        have hk_flat : k ∈ Tflat := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk_c.1.1.trans hk_c.1.2.symm⟩
        rcases hk_c.2 with ⟨hc_k1, hc_k2⟩ | ⟨hc_k2, hc_k1⟩
        · have hf1_eq : f1 = C.face1 k := hface_inj
            ((face3_eq_of_isCyclicTriple pts hc1).trans (face3_eq_of_isCyclicTriple pts hc_k1).symm)
          have hstep : C.dualGraph.adj Tflat f1 (C.face2 k) := ⟨k, hk_flat, Or.inl (by rw [hf1_eq]; rfl)⟩
          exact Relation.ReflTransGen.head hstep
            (ih (C.face2 k) f2 (u + 1) v ⟨by omega, by omega⟩ hv hk_c.1.2 h2p hc_k2 hc2 (by omega) (by omega))
        · have hf1_eq : f1 = C.face2 k := hface_inj
            ((face3_eq_of_isCyclicTriple pts hc1).trans (face3_eq_of_isCyclicTriple pts hc_k2).symm)
          have hstep : C.dualGraph.adj Tflat f1 (C.face1 k) := ⟨k, hk_flat, Or.inr (by rw [hf1_eq]; rfl)⟩
          exact Relation.ReflTransGen.head hstep
            (ih (C.face1 k) f2 (u + 1) v ⟨by omega, by omega⟩ hv hk_c.1.1 h2p hc_k1 hc2 (by omega) (by omega))
    rcases le_total a b with hab | hba
    · exact hle_reach (b - a) fi fj a b ha hb rfl hown_j hcyc_i hcyc_j hab rfl
    · exact C.dualGraph.reachable_symm Tflat (hle_reach (a - b) fj fi b a hb ha hown_j rfl hcyc_j hcyc_i hba rfl)
  have hreach_mono : ∀ {A B : Finset C.EdgeIdx}, A ⊆ B → ∀ x y,
      C.dualGraph.Reachable A x y → C.dualGraph.Reachable B x y := by
    intro A B hAB x y h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hstep ih =>
      rcases hstep with ⟨k, hk, hend⟩
      exact Relation.ReflTransGen.tail ih ⟨k, hAB hk, hend⟩
  have hH_conn : C.dualGraph.Connected H := by
    intro fi fj
    have hpoly_reach := hTpoly_conn (owner fi) (owner fj)
    have hlift : ∀ p q : Fin capPolys.length, Gpoly.Reachable Tpoly p q →
        ∀ a b : C.FaceIdx, owner a = p → owner b = q → C.dualGraph.Reachable H a b := by
      intro p q hr
      induction hr with
      | refl =>
        intro a b ha hb
        exact hreach_mono Finset.subset_union_left a b (hintra_reach a b (ha.trans hb.symm))
      | @tail r s _ hrs ih =>
        intro a b ha hb
        rcases hrs with ⟨⟨k, hkne⟩, hkT, hend⟩
        have hkH : k ∈ H := Finset.mem_union_right _ (Finset.mem_image_of_mem Subtype.val hkT)
        rcases hend with h1 | h2
        · have hr1 : owner (C.face1 k) = r := (Prod.mk.inj h1).1
          have hs2 : owner (C.face2 k) = s := (Prod.mk.inj h1).2
          have ha1 := ih a (C.face1 k) ha hr1
          have hstep : C.dualGraph.adj H (C.face1 k) (C.face2 k) := ⟨k, hkH, Or.inl rfl⟩
          have h2b : C.dualGraph.Reachable H (C.face2 k) b :=
            hreach_mono Finset.subset_union_left (C.face2 k) b (hintra_reach _ _ (hs2.trans hb.symm))
          exact (Relation.ReflTransGen.tail ha1 hstep).trans h2b
        · have hr2 : owner (C.face2 k) = r := (Prod.mk.inj h2).2
          have hs1 : owner (C.face1 k) = s := (Prod.mk.inj h2).1
          have ha2 := ih a (C.face2 k) ha hr2
          have hstep : C.dualGraph.adj H (C.face2 k) (C.face1 k) := ⟨k, hkH, Or.inr rfl⟩
          have h1b : C.dualGraph.Reachable H (C.face1 k) b :=
            hreach_mono Finset.subset_union_left (C.face1 k) b (hintra_reach _ _ (hs1.trans hb.symm))
          exact (Relation.ReflTransGen.tail ha2 hstep).trans h1b
    exact hlift (owner fi) (owner fj) hpoly_reach fi fj rfl rfl
  -- Call `C.cap_rimForest_of_connected_dual H hH_conn`!
  obtain ⟨par, T, hrim, hTH, hTacyc, hTconn, hTcard, hTcompl, _⟩ :=
    C.cap_rimForest_of_connected_dual H hH_conn
  have hT_eq_H : T = H := Finset.eq_of_subset_of_card_le hTH (by omega)
  -- Prove every `k ∈ T` is hinged in `ψ`!
  have hThinged : ∀ k ∈ T, Hinged ψ (C.faceFinset pts (C.face1 k)) (C.faceFinset pts (C.face2 k)) := by
    intro k hkT
    rw [hT_eq_H] at hkT
    have he1_m : edgeInFace C.intEdges[k] C.faces[C.face1 k] :=
      (C.edgeInFace_iff_eq_face1_or_face2 k (C.face1 k)).mpr (Or.inl rfl)
    have he2_m : edgeInFace C.intEdges[k] C.faces[C.face2 k] :=
      (C.edgeInFace_iff_eq_face1_or_face2 k (C.face2 k)).mpr (Or.inr rfl)
    have hne_e : pts C.intEdges[k].1 ≠ pts C.intEdges[k].2 :=
      fun h => ne_of_lt (C.intEdges_lt _ (List.getElem_mem k.isLt)) (hpts h)
    rcases Finset.mem_union.mp hkT with hkF | hkP
    · -- Flat edge: `owner (C.face1 k) = owner (C.face2 k)`, so `ψ (face1 k) = ψ (face2 k)`!
      have hown_eq : owner (C.face1 k) = owner (C.face2 k) := (Finset.mem_filter.mp hkF).2
      refine ⟨pts C.intEdges[k].1, pts C.intEdges[k].2, hne_e,
        (C.mem_faceFinset_iff pts hpts _ _).mpr he1_m.1,
        (C.mem_faceFinset_iff pts hpts _ _).mpr he1_m.2,
        (C.mem_faceFinset_iff pts hpts _ _).mpr he2_m.1,
        (C.mem_faceFinset_iff pts hpts _ _).mpr he2_m.2,
        by rw [hψ_eq, hψ_eq]; exact congrArg (fun q => φ (capPolyFinset pts capPolys[q]) (pts C.intEdges[k].1)) hown_eq,
        by rw [hψ_eq, hψ_eq]; exact congrArg (fun q => φ (capPolyFinset pts capPolys[q]) (pts C.intEdges[k].2)) hown_eq⟩
    · -- Cross-polygon edge in `Tpoly ⊆ Hcross`!
      obtain ⟨⟨k', hk'ne⟩, hk'T, rfl⟩ := Finset.mem_image.mp hkP
      have hHφ := (Finset.mem_filter.mp (hTpoly_sub hk'T)).2
      -- Both `C.intEdges[k'].1` and `C.intEdges[k'].2` lie in `capPolys[owner (face1 k')] ∩ capPolys[owner (face2 k')]`,
      -- and by `hinterOk` that intersection has size `≤ 2`, so the two hinged vertices of `hHφ` MUST be `C.intEdges[k']`!
      set p1 := owner (C.face1 k')
      set p2 := owner (C.face2 k')
      have he1_p1 : C.intEdges[k'].1 ∈ capPolys[p1] :=
        (mem_capPolyFinset_iff hpts _ _).mp (hface_sub_owner _ ((C.mem_faceFinset_iff pts hpts _ _).mpr he1_m.1))
      have he2_p1 : C.intEdges[k'].2 ∈ capPolys[p1] :=
        (mem_capPolyFinset_iff hpts _ _).mp (hface_sub_owner _ ((C.mem_faceFinset_iff pts hpts _ _).mpr he1_m.2))
      have he1_p2 : C.intEdges[k'].1 ∈ capPolys[p2] :=
        (mem_capPolyFinset_iff hpts _ _).mp (hface_sub_owner _ ((C.mem_faceFinset_iff pts hpts _ _).mpr he2_m.1))
      have he2_p2 : C.intEdges[k'].2 ∈ capPolys[p2] :=
        (mem_capPolyFinset_iff hpts _ _).mp (hface_sub_owner _ ((C.mem_faceFinset_iff pts hpts _ _).mpr he2_m.2))
      set common := capPolys[p1].filter fun v => capPolys[p2].contains v
      have hnd_c : common.Nodup := (hpoly_nd p1).filter _
      have hint := hinterOk p1 (List.mem_finRange _) p2 (List.mem_finRange _)
      simp only [hk'ne, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hint
      have hsub_c : ({C.intEdges[k'].1, C.intEdges[k'].2} : Finset (Fin C.n)) ⊆ common.toFinset := by
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact List.mem_toFinset.mpr (List.mem_filter.mpr ⟨he1_p1, List.contains_iff_mem.mpr he1_p2⟩)
        · exact List.mem_toFinset.mpr (List.mem_filter.mpr ⟨he2_p1, List.contains_iff_mem.mpr he2_p2⟩)
      have hcard_pair : ({C.intEdges[k'].1, C.intEdges[k'].2} : Finset (Fin C.n)).card = 2 :=
        Finset.card_pair (ne_of_lt (C.intEdges_lt _ (List.getElem_mem k'.isLt)))
      have hcommon_eq : common.toFinset = {C.intEdges[k'].1, C.intEdges[k'].2} :=
        (Finset.eq_of_subset_of_card_le hsub_c (by rw [List.toFinset_card_of_nodup hnd_c, hcard_pair]; exact hint.1)).symm
      rcases hHφ with ⟨u3, v3, huv3, hu1, hv1, hu2, hv2, hφu, hφv⟩
      have hmem_pair : ∀ z, z ∈ capPolyFinset pts capPolys[p1] → z ∈ capPolyFinset pts capPolys[p2] →
          z = pts C.intEdges[k'].1 ∨ z = pts C.intEdges[k'].2 := by
        intro z hz1 hz2
        unfold capPolyFinset at hz1; rw [List.mem_toFinset, List.mem_map] at hz1
        obtain ⟨w, hw1, rfl⟩ := hz1
        have hw2 : w ∈ capPolys[p2] := (mem_capPolyFinset_iff hpts _ w).mp hz2
        have hwc : w ∈ common.toFinset := List.mem_toFinset.mpr (List.mem_filter.mpr ⟨hw1, List.contains_iff_mem.mpr hw2⟩)
        rw [hcommon_eq, Finset.mem_insert, Finset.mem_singleton] at hwc
        rcases hwc with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr rfl
      have hagree : φ (capPolyFinset pts capPolys[p1]) (pts C.intEdges[k'].1) =
                    φ (capPolyFinset pts capPolys[p2]) (pts C.intEdges[k'].1) ∧
                    φ (capPolyFinset pts capPolys[p1]) (pts C.intEdges[k'].2) =
                    φ (capPolyFinset pts capPolys[p2]) (pts C.intEdges[k'].2) := by
        rcases hmem_pair u3 hu1 hu2 with rfl | rfl <;> rcases hmem_pair v3 hv1 hv2 with rfl | rfl
        · exact absurd rfl huv3
        · exact ⟨hφu, hφv⟩
        · exact ⟨hφv, hφu⟩
        · exact absurd rfl huv3
      refine ⟨pts C.intEdges[k'].1, pts C.intEdges[k'].2, hne_e,
        (C.mem_faceFinset_iff pts hpts _ _).mpr he1_m.1,
        (C.mem_faceFinset_iff pts hpts _ _).mpr he1_m.2,
        (C.mem_faceFinset_iff pts hpts _ _).mpr he2_m.1,
        (C.mem_faceFinset_iff pts hpts _ _).mpr he2_m.2,
        by rw [hψ_eq, hψ_eq]; exact hagree.1,
        by rw [hψ_eq, hψ_eq]; exact hagree.2⟩
  -- Prove NO edge in `flatEdges` is cut by `par`!
  have hflat_uncut : ∀ e ∈ flatEdges, par e.1 ≠ e.2 ∧ par e.2 ≠ e.1 := by
    intro e he
    have hin := hflatSubOk e he
    unfold inUndirEdges at hin
    obtain ⟨ek, hek_mem, hek_eq⟩ := List.any_eq_true.mp hin
    obtain ⟨k, hk_lt, rfl⟩ := List.mem_iff_getElem.mp hek_mem
    have hiff := hflatIffOk ⟨k, hk_lt⟩ (List.mem_finRange _)
    have hflat_k : inUndirEdges flatEdges C.intEdges[(⟨k, hk_lt⟩ : C.EdgeIdx)].1 C.intEdges[(⟨k, hk_lt⟩ : C.EdgeIdx)].2 = true := by
      unfold inUndirEdges; rw [List.any_eq_true]
      refine ⟨e, he, ?_⟩
      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hek_eq ⊢
      rcases hek_eq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨h1.symm, h2.symm⟩
      · exact Or.inr ⟨h2.symm, h1.symm⟩
    have hown_k : owner (C.face1 ⟨k, hk_lt⟩) = owner (C.face2 ⟨k, hk_lt⟩) := by
      rw [hflat_k] at hiff; exact beq_iff_eq.mp hiff
    have hkT : (⟨k, hk_lt⟩ : C.EdgeIdx) ∈ T := by
      rw [hT_eq_H]; exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hown_k⟩)
    have hnotcut : ¬ (par C.intEdges[k].1 = C.intEdges[k].2 ∨ par C.intEdges[k].2 = C.intEdges[k].1) :=
      fun h => (hTcompl ⟨k, hk_lt⟩).mpr h hkT
    push Not at hnotcut
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hek_eq
    rcases hek_eq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [← h1, ← h2]; exact hnotcut
    · rw [← h1, ← h2]; exact ⟨hnotcut.2, hnotcut.1⟩
  exact ⟨ψ, par, T, hdevψ, hnoψ, hrim, hTacyc, hTconn, hTcard, hThinged, hTcompl, hflat_uncut⟩

/-! ## Section 2: Polygonal Strong Cap 0 LRAT Bridge -/

set_option maxHeartbeats 800000 in
/-- Extract asymptotic `CapFrames` from an explicit rim forest `(par, T)` and non-overlapping
development `φ` (verbatim logic of `AsymptoticCap.exists_frames_of_nonoverlapping`, without
re-extracting `(par, T)` so flat-edge avoidance is preserved!). -/
theorem exists_frames_of_nonoverlapping_of_dual_tree (ac : AsymptoticCap) (F : CapFrame)
    {s : ℝ} (hs0 : 0 < s) (φ : Finset E3 → E3 → E2)
    (par : Fin ac.C.n → Fin ac.C.n) (T : Finset ac.C.EdgeIdx)
    (hdev : IsDevelopment (ac.capFaceFinsets F s) φ)
    (hno : ¬ Overlaps (ac.capFaceFinsets F s) φ)
    (_hrim : ac.C.IsRimForest par)
    (hTconn : ac.C.dualGraph.Connected T)
    (hTcard : T.card + 1 = ac.C.faces.length)
    (hThinged : ∀ k ∈ T, Hinged φ (ac.C.faceFinset (ac.pts F s) (ac.C.face1 k))
                                  (ac.C.faceFinset (ac.pts F s) (ac.C.face2 k)))
    (hTcompl : ∀ k : ac.C.EdgeIdx,
      k ∉ T ↔ par ac.C.intEdges[k].1 = ac.C.intEdges[k].2 ∨
              par ac.C.intEdges[k].2 = ac.C.intEdges[k].1) :
    ∃ (φ' : Finset E3 → E3 → E2) (fr : CapFrames ac (s ^ 2) par),
      IsDevelopment (ac.capFaceFinsets F s) φ' ∧
      (∀ A B, Hinged φ A B ↔ Hinged φ' A B) ∧
      ¬ Overlaps (ac.capFaceFinsets F s) φ' ∧
      ∀ i : ac.C.FaceIdx, ∀ v : Fin ac.C.n, memFace v ac.C.faces[i] →
        φ' (ac.C.faceFinset (ac.pts F s) i) (ac.pts F s v) = fr.X i (ac.P v) := by
  classical
  set t : ℝ := s ^ 2
  have ht0 : 0 ≤ t := sq_nonneg s
  let f₀ : ac.C.FaceIdx := ⟨0, ac.C.faces_nonempty⟩
  set a₀ := ac.C.faces[f₀].1
  set b₀ := ac.C.faces[f₀].2.1
  set c₀ := ac.C.faces[f₀].2.2
  have hf₀_mem : ac.C.faceFinset (ac.pts F s) f₀ ∈ ac.capFaceFinsets F s :=
    Finset.mem_image_of_mem _ (Finset.mem_univ f₀)
  have hmem_a0 : ac.pts F s a₀ ∈ ac.C.faceFinset (ac.pts F s) f₀ :=
    (ac.C.mem_faceFinset_iff _ (ac.pts_inj F s) f₀ a₀).mpr (Or.inl rfl)
  have hmem_b0 : ac.pts F s b₀ ∈ ac.C.faceFinset (ac.pts F s) f₀ :=
    (ac.C.mem_faceFinset_iff _ (ac.pts_inj F s) f₀ b₀).mpr (Or.inr (Or.inl rfl))
  have hmem_c0 : ac.pts F s c₀ ∈ ac.C.faceFinset (ac.pts F s) f₀ :=
    (ac.C.mem_faceFinset_iff _ (ac.pts_inj F s) f₀ c₀).mpr (Or.inr (Or.inr rfl))
  have hL0 : 0 < dist (ac.pts F s a₀) (ac.pts F s b₀) := by
    rw [dist_pos]; exact fun h => (ac.face_corners_ne f₀).1 (ac.pts_inj F s h)
  have hflat_ab : dist (flat t (ac.grad f₀) (ac.P a₀)) (flat t (ac.grad f₀) (ac.P b₀)) =
      dist (ac.pts F s a₀) (ac.pts F s b₀) :=
    ac.dist_flat_eq_dist_pts F s f₀ (Or.inl rfl) (Or.inr (Or.inl rfl))
  have hdist_eq0 : dist (φ (ac.C.faceFinset (ac.pts F s) f₀) (ac.pts F s a₀))
                        (φ (ac.C.faceFinset (ac.pts F s) f₀) (ac.pts F s b₀)) =
      dist (flat t (ac.grad f₀) (ac.P a₀)) (flat t (ac.grad f₀) (ac.P b₀)) :=
    (hdev _ hf₀_mem _ hmem_a0 _ hmem_b0).trans hflat_ab.symm
  obtain ⟨Φ₀, hΦ₀a, hΦ₀b⟩ := exists_rigid_of_dist_eq hdist_eq0
    (by rw [hdev _ hf₀_mem _ hmem_a0 _ hmem_b0]; exact hL0)
  let φ1 : Finset E3 → E3 → E2 := fun face q => Φ₀.toAffineIsometryEquiv (φ face q)
  have hpost1 := development_postcomp_affineIsometry (F := ac.capFaceFinsets F s) (φ := φ)
    Φ₀.toAffineIsometryEquiv
  have hdev1 : IsDevelopment (ac.capFaceFinsets F s) φ1 := hpost1.1 hdev
  have hno1 : ¬ Overlaps (ac.capFaceFinsets F s) φ1 := fun h => hno (hpost1.2.2.mpr h)
  have hdet1_ne : det2 (φ1 (ac.C.faceFinset (ac.pts F s) f₀) (ac.pts F s a₀))
                       (φ1 (ac.C.faceFinset (ac.pts F s) f₀) (ac.pts F s b₀))
                       (φ1 (ac.C.faceFinset (ac.pts F s) f₀) (ac.pts F s c₀)) ≠ 0 := by
    have hsq : det2 (φ1 (ac.C.faceFinset (ac.pts F s) f₀) (ac.pts F s a₀))
                    (φ1 (ac.C.faceFinset (ac.pts F s) f₀) (ac.pts F s b₀))
                    (φ1 (ac.C.faceFinset (ac.pts F s) f₀) (ac.pts F s c₀)) ^ 2 =
        det2 (flat t (ac.grad f₀) (ac.P a₀))
             (flat t (ac.grad f₀) (ac.P b₀))
             (flat t (ac.grad f₀) (ac.P c₀)) ^ 2 := by
      have hsq_eq : ∀ a b c : E2, det2 a b c ^ 2 =
          dist a b ^ 2 * dist a c ^ 2 -
          ((dist a b ^ 2 + dist a c ^ 2 - dist b c ^ 2) / 2) ^ 2 := by
        intro a b c; unfold det2
        rw [e2_dist_sq a b, e2_dist_sq a c, e2_dist_sq b c]; ring
      rw [hsq_eq, hsq_eq,
        hdev1 _ hf₀_mem _ hmem_a0 _ hmem_b0, hdev1 _ hf₀_mem _ hmem_a0 _ hmem_c0,
        hdev1 _ hf₀_mem _ hmem_b0 _ hmem_c0, hflat_ab,
        ac.dist_flat_eq_dist_pts F s f₀ (Or.inl rfl) (Or.inr (Or.inr rfl)),
        ac.dist_flat_eq_dist_pts F s f₀ (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl))]
    intro h0; rw [h0, zero_pow (by decide : 2 ≠ 0)] at hsq
    nlinarith [sq_pos_of_pos (ac.det2_flat_face_pos ht0 f₀)]
  have hex_norm : ∃ φ' : Finset E3 → E3 → E2,
      IsDevelopment (ac.capFaceFinsets F s) φ' ∧
      (∀ A B, Hinged φ A B ↔ Hinged φ' A B) ∧
      ¬ Overlaps (ac.capFaceFinsets F s) φ' ∧
      (∀ v : Fin ac.C.n, memFace v ac.C.faces[f₀] →
        φ' (ac.C.faceFinset (ac.pts F s) f₀) (ac.pts F s v) = flat t (ac.grad f₀) (ac.P v)) := by
    rcases lt_or_gt_of_ne hdet1_ne with hneg | hpos
    · let φ2 : Finset E3 → E3 → E2 := fun face q => reflectXAffineIsometryEquiv (φ1 face q)
      have hpost2 := development_postcomp_affineIsometry (F := ac.capFaceFinsets F s) (φ := φ1)
        reflectXAffineIsometryEquiv
      have hdev2 : IsDevelopment (ac.capFaceFinsets F s) φ2 := hpost2.1 hdev1
      have hdet2_pos : 0 < det2 (φ2 (ac.C.faceFinset (ac.pts F s) f₀) (ac.pts F s a₀))
                                (φ2 (ac.C.faceFinset (ac.pts F s) f₀) (ac.pts F s b₀))
                                (φ2 (ac.C.faceFinset (ac.pts F s) f₀) (ac.pts F s c₀)) := by
        simp only [φ2, reflectXAffineIsometryEquiv_apply, det2_reflectX]; linarith
      obtain ⟨Φ₂, hΦ₂a, hΦ₂b, hΦ₂c⟩ := exists_rigid_between_triangles hL0
        (hdev2 _ hf₀_mem _ hmem_a0 _ hmem_b0)
        (hdev2 _ hf₀_mem _ hmem_a0 _ hmem_c0)
        (hdev2 _ hf₀_mem _ hmem_b0 _ hmem_c0)
        hflat_ab
        (ac.dist_flat_eq_dist_pts F s f₀ (Or.inl rfl) (Or.inr (Or.inr rfl)))
        (ac.dist_flat_eq_dist_pts F s f₀ (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl)))
        hdet2_pos (ac.det2_flat_face_pos ht0 f₀)
      let φ' : Finset E3 → E3 → E2 := fun face q => Φ₂.toAffineIsometryEquiv (φ2 face q)
      have hpost3 := development_postcomp_affineIsometry (F := ac.capFaceFinsets F s) (φ := φ2)
        Φ₂.toAffineIsometryEquiv
      refine ⟨φ', hpost3.1 hdev2, fun A B => (hpost1.2.1 A B).trans ((hpost2.2.1 A B).trans (hpost3.2.1 A B)),
        fun h => hno1 (hpost2.2.2.mpr (hpost3.2.2.mpr h)), ?_⟩
      intro v hv
      rcases hv with rfl | rfl | rfl
      · simpa [φ', Rigid2D.toAffineIsometryEquiv_apply, a₀, t] using hΦ₂a
      · simpa [φ', Rigid2D.toAffineIsometryEquiv_apply, b₀, t] using hΦ₂b
      · simpa [φ', Rigid2D.toAffineIsometryEquiv_apply, c₀, t] using hΦ₂c
    · refine ⟨φ1, hdev1, hpost1.2.1, hno1, ?_⟩
      have ha1 : φ1 (ac.C.faceFinset (ac.pts F s) f₀) (ac.pts F s a₀) = flat t (ac.grad f₀) (ac.P a₀) := by
        simpa [φ1, Rigid2D.toAffineIsometryEquiv_apply] using hΦ₀a
      have hb1 : φ1 (ac.C.faceFinset (ac.pts F s) f₀) (ac.pts F s b₀) = flat t (ac.grad f₀) (ac.P b₀) := by
        simpa [φ1, Rigid2D.toAffineIsometryEquiv_apply] using hΦ₀b
      have hc1 : φ1 (ac.C.faceFinset (ac.pts F s) f₀) (ac.pts F s c₀) = flat t (ac.grad f₀) (ac.P c₀) := by
        have h1 := eq_placeThird2D_of_dist_of_det2_pos
          (hdev1 _ hf₀_mem _ hmem_a0 _ hmem_b0) hL0
          (hdev1 _ hf₀_mem _ hmem_a0 _ hmem_c0)
          (hdev1 _ hf₀_mem _ hmem_b0 _ hmem_c0) hpos
        have h2 := eq_placeThird2D_of_dist_of_det2_pos hflat_ab hL0
          (ac.dist_flat_eq_dist_pts F s f₀ (Or.inl rfl) (Or.inr (Or.inr rfl)))
          (ac.dist_flat_eq_dist_pts F s f₀ (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl)))
          (ac.det2_flat_face_pos ht0 f₀)
        rw [h1, h2, ha1, hb1]
      intro v hv; rcases hv with rfl | rfl | rfl; exact ha1; exact hb1; exact hc1
  obtain ⟨φ', hdev', hhinge_iff, hno', hφ'_root⟩ := hex_norm
  have hwalk_frame : ∀ (i : ac.C.FaceIdx) (P : List ac.C.EdgeIdx),
      ac.C.dualGraph.IsWalk T f₀ i P →
      ∃ Φi : Rigid2D,
        rotErr Φi.θ ≤ (P.length : ℝ) * ac.Gmax ^ 2 * t ∧
        ‖Φi.t‖ ≤ (P.length : ℝ) * (2 * ac.Gmax ^ 2 * ac.Rmax * t) ∧
        (∀ v : Fin ac.C.n, memFace v ac.C.faces[i] →
          φ' (ac.C.faceFinset (ac.pts F s) i) (ac.pts F s v) = Φi.apply (flat t (ac.grad i) (ac.P v))) := by
    intro i P hP
    suffices hrev : ∀ (Q : List ac.C.EdgeIdx) (j : ac.C.FaceIdx),
        ac.C.dualGraph.IsWalk T j f₀ Q →
        ∃ Φj : Rigid2D,
          rotErr Φj.θ ≤ (Q.length : ℝ) * ac.Gmax ^ 2 * t ∧
          ‖Φj.t‖ ≤ (Q.length : ℝ) * (2 * ac.Gmax ^ 2 * ac.Rmax * t) ∧
          (∀ v : Fin ac.C.n, memFace v ac.C.faces[j] →
            φ' (ac.C.faceFinset (ac.pts F s) j) (ac.pts F s v) = Φj.apply (flat t (ac.grad j) (ac.P v))) by
      simpa [List.length_reverse] using hrev P.reverse i hP.reverse
    intro Q
    induction Q with
    | nil =>
      intro j hW; cases hW
      exact ⟨Rigid2D.id, by simp [Rigid2D.id, rotErr_zero], by simp [Rigid2D.id],
        fun v hv => by simpa [Rigid2D.apply_id] using hφ'_root v hv⟩
    | cons k Q' ih =>
      intro j hW
      cases hW with
      | @cons _ w _ _ _ hkT hend hQ' =>
        obtain ⟨Φw, hrot_w, htau_w, hφ_w⟩ := ih w hQ'
        set u0 := ac.C.intEdges[k].1
        set v0 := ac.C.intEdges[k].2
        have hadj0 : primalAdj ac.C.intEdges u0 v0 := Or.inl (List.getElem_mem k.isLt)
        have hhinged_k : Hinged φ' (ac.C.faceFinset (ac.pts F s) (ac.C.face1 k))
                                   (ac.C.faceFinset (ac.pts F s) (ac.C.face2 k)) :=
          (hhinge_iff _ _).mp (hThinged k hkT)
        have hex_uv : ∃ u v : Fin ac.C.n,
            primalAdj ac.C.intEdges u v ∧ w = ac.leftFace u v ∧ j = ac.rightFace u v ∧
            Hinged φ' (ac.C.faceFinset (ac.pts F s) (ac.leftFace u v))
                      (ac.C.faceFinset (ac.pts F s) (ac.rightFace u v)) := by
          rcases ac.leftFace_rightFace_of_edgeIdx k with ⟨hL1, hR2⟩ | ⟨hL2, hR1⟩
          · rcases hend with h1 | h2
            · refine ⟨v0, u0, ac.primalAdj_symm hadj0, (Prod.mk.inj h1).2.symm.trans hR2.symm,
                (Prod.mk.inj h1).1.symm.trans hL1.symm, ?_⟩
              change Hinged φ' (ac.C.faceFinset (ac.pts F s) (ac.rightFace u0 v0))
                               (ac.C.faceFinset (ac.pts F s) (ac.leftFace u0 v0))
              rw [hL1, hR2]; exact hinged_symm φ' hhinged_k
            · refine ⟨u0, v0, hadj0, (Prod.mk.inj h2).1.symm.trans hL1.symm,
                (Prod.mk.inj h2).2.symm.trans hR2.symm, by rw [hL1, hR2]; exact hhinged_k⟩
          · rcases hend with h1 | h2
            · refine ⟨u0, v0, hadj0, (Prod.mk.inj h1).2.symm.trans hL2.symm,
                (Prod.mk.inj h1).1.symm.trans hR1.symm, by rw [hL2, hR1]; exact hinged_symm φ' hhinged_k⟩
            · refine ⟨v0, u0, ac.primalAdj_symm hadj0, (Prod.mk.inj h2).1.symm.trans hR1.symm,
                (Prod.mk.inj h2).2.symm.trans hL2.symm, ?_⟩
              change Hinged φ' (ac.C.faceFinset (ac.pts F s) (ac.rightFace u0 v0))
                               (ac.C.faceFinset (ac.pts F s) (ac.leftFace u0 v0))
              rw [hL2, hR1]; exact hhinged_k
        obtain ⟨u, v, huv, rfl, rfl, hhinged_LR⟩ := hex_uv
        obtain ⟨heq_u, heq_v⟩ := ac.hinged_eq_endpoints huv hhinged_LR
        have hdL := ac.leftFace_hasDirEdge huv
        have hdR := ac.rightFace_hasDirEdge huv
        obtain ⟨h12L, h13L, h23L⟩ := ac.face_corners_ne (ac.leftFace u v)
        obtain ⟨h12R, h13R, h23R⟩ := ac.face_corners_ne (ac.rightFace u v)
        obtain ⟨huL, hvL⟩ := hasDirEdge_mem hdL
        obtain ⟨hvR, huR⟩ := hasDirEdge_mem hdR
        set wL := succInFace ac.C.faces[ac.leftFace u v] v
        set wR := succInFace ac.C.faces[ac.rightFace u v] u
        have hwL_mem : memFace wL ac.C.faces[ac.leftFace u v] := memFace_succInFace _ v
        have hwR_mem : memFace wR ac.C.faces[ac.rightFace u v] := memFace_succInFace _ u
        have hdetL_pos : 0 < det2 (φ' (ac.C.faceFinset (ac.pts F s) (ac.leftFace u v)) (ac.pts F s u))
                                  (φ' (ac.C.faceFinset (ac.pts F s) (ac.leftFace u v)) (ac.pts F s v))
                                  (φ' (ac.C.faceFinset (ac.pts F s) (ac.leftFace u v)) (ac.pts F s wL)) := by
          rw [hφ_w u huL, hφ_w v hvL, hφ_w wL hwL_mem, Φw.det2_apply, det2_flat,
            ← det2_of_hasDirEdge ac.P h12L h13L h23L hdL]
          have hk0 : 0 ≤ flatK t (ac.grad (ac.leftFace u v)) := flatK_nonneg ht0 _
          exact mul_pos (by positivity) (ac.face_pos _)
        have hLvu : 0 < dist (ac.pts F s v) (ac.pts F s u) := by
          rw [dist_pos]; exact fun h => (ac.primalAdj_ne huv).symm (ac.pts_inj F s h)
        have hstep := hinge_unfold_unique hdev' hno'
          (Finset.mem_image_of_mem _ (Finset.mem_univ _))
          (Finset.mem_image_of_mem _ (Finset.mem_univ _))
          (fun h => ac.leftFace_ne_rightFace huv (ac.faceFinset_inj F s h))
          (triple_eq_of_hasDirEdge (ac.pts F s) h12L h13L h23L hdL)
          (triple_eq_of_hasDirEdge (ac.pts F s) h12R h13R h23R hdR)
          heq_u heq_v hLvu (ac.triHeight3D_face_pos F s (ac.rightFace u v) hdR) hdetL_pos
        have hdetR_flat : 0 < det2 (flat t (ac.grad (ac.rightFace u v)) (ac.P v))
                                   (flat t (ac.grad (ac.rightFace u v)) (ac.P u))
                                   (flat t (ac.grad (ac.rightFace u v)) (ac.P wR)) := by
          rw [det2_flat, ← det2_of_hasDirEdge ac.P h12R h13R h23R hdR]
          have hk0 : 0 ≤ flatK t (ac.grad (ac.rightFace u v)) := flatK_nonneg ht0 _
          exact mul_pos (by positivity) (ac.face_pos _)
        have hfR_mem : ac.C.faceFinset (ac.pts F s) (ac.rightFace u v) ∈ ac.capFaceFinsets F s :=
          Finset.mem_image_of_mem _ (Finset.mem_univ _)
        obtain ⟨Φj, hΦjv, hΦju, hΦjw⟩ := exists_rigid_between_triangles hLvu
          (ac.dist_flat_eq_dist_pts F s (ac.rightFace u v) hvR huR)
          (ac.dist_flat_eq_dist_pts F s (ac.rightFace u v) hvR hwR_mem)
          (ac.dist_flat_eq_dist_pts F s (ac.rightFace u v) huR hwR_mem)
          (hdev' _ hfR_mem _ ((ac.C.mem_faceFinset_iff _ (ac.pts_inj F s) _ _).mpr hvR)
                           _ ((ac.C.mem_faceFinset_iff _ (ac.pts_inj F s) _ _).mpr huR))
          (hdev' _ hfR_mem _ ((ac.C.mem_faceFinset_iff _ (ac.pts_inj F s) _ _).mpr hvR)
                           _ ((ac.C.mem_faceFinset_iff _ (ac.pts_inj F s) _ _).mpr hwR_mem))
          (hdev' _ hfR_mem _ ((ac.C.mem_faceFinset_iff _ (ac.pts_inj F s) _ _).mpr huR)
                           _ ((ac.C.mem_faceFinset_iff _ (ac.pts_inj F s) _ _).mpr hwR_mem))
          hdetR_flat hstep.1
        have hφ_j : ∀ z : Fin ac.C.n, memFace z ac.C.faces[ac.rightFace u v] →
            φ' (ac.C.faceFinset (ac.pts F s) (ac.rightFace u v)) (ac.pts F s z) =
              Φj.apply (flat t (ac.grad (ac.rightFace u v)) (ac.P z)) := by
          intro z hz
          have hmem3 : z ∈ ({v, u, wR} : Finset (Fin ac.C.n)) := by
            have ht3 := triple_eq_of_hasDirEdge id h12R h13R h23R hdR
            simp only [id_eq] at ht3; rw [← ht3, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton]
            exact hz
          simp only [Finset.mem_insert, Finset.mem_singleton] at hmem3
          rcases hmem3 with rfl | rfl | rfl
          · exact hΦjv.symm
          · exact hΦju.symm
          · exact hΦjw.symm
        have eu : Φw.apply (flat t (ac.grad (ac.leftFace u v)) (ac.P u)) =
            Φj.apply (flat t (ac.grad (ac.rightFace u v)) (ac.P u)) := by
          rw [← hφ_w u huL, heq_u, hφ_j u huR]
        have ev : Φw.apply (flat t (ac.grad (ac.leftFace u v)) (ac.P v)) =
            Φj.apply (flat t (ac.grad (ac.rightFace u v)) (ac.P v)) := by
          rw [← hφ_w v hvL, heq_v, hφ_j v hvR]
        obtain ⟨hrot_step, htau_step⟩ := ac.trans_step ht0
          (ac.norm_grad_le _) (ac.norm_grad_le _) (ac.norm_P_le u)
          (fun h => ac.primalAdj_ne huv (ac.P_inj h)) eu ev
        refine ⟨Φj, ?_, ?_, hφ_j⟩
        · simp only [List.length_cons, Nat.cast_add, Nat.cast_one]; linarith
        · simp only [List.length_cons, Nat.cast_add, Nat.cast_one]; linarith
  have hface_ex : ∀ i : ac.C.FaceIdx, ∃ Φi : Rigid2D,
      rotErr Φi.θ ≤ ac.C_rot * t ∧
      ‖Φi.t‖ ≤ ac.C_tau * t ∧
      (∀ v : Fin ac.C.n, memFace v ac.C.faces[i] →
        φ' (ac.C.faceFinset (ac.pts F s) i) (ac.pts F s v) = Φi.apply (flat t (ac.grad i) (ac.P v))) := by
    intro i
    obtain ⟨P, hP⟩ := (ac.C.dualGraph.reachable_iff_exists_trail T f₀ i).mp (hTconn f₀ i)
    obtain ⟨Φi, hrot_i, htau_i, hφ_i⟩ := hwalk_frame i P hP.1
    have hlen : P.length ≤ ac.C.faces.length := by
      have hsub : P.toFinset ⊆ T := fun e he => hP.1.mem_edges (List.mem_toFinset.mp he)
      have hcard_le : P.length ≤ T.card := by
        rw [← List.toFinset_card_of_nodup hP.2]; exact Finset.card_le_card hsub
      omega
    have hlenR : (P.length : ℝ) ≤ ac.mFaces := by unfold AsymptoticCap.mFaces; exact_mod_cast hlen
    refine ⟨Φi, ?_, ?_, hφ_i⟩
    · unfold AsymptoticCap.C_rot
      have : 0 ≤ ac.Gmax ^ 2 * t := by positivity
      nlinarith
    · unfold AsymptoticCap.C_tau
      have := ac.Rmax_pos
      have : 0 ≤ 2 * ac.Gmax ^ 2 * ac.Rmax * t := by positivity
      nlinarith
  let Φ : ac.C.FaceIdx → Rigid2D := fun i => (hface_ex i).choose
  have hΦ_spec := fun i => (hface_ex i).choose_spec
  let fr : CapFrames ac t par :=
    { Φ := Φ
      hrot := fun i => (hΦ_spec i).1
      htau := fun i => (hΦ_spec i).2.1
      hinge := by
        intro u v huv hp1 hp2
        obtain ⟨k, hk⟩ := ac.exists_edgeIdx_of_primalAdj huv
        have hkT : k ∈ T := by
          by_contra hknot
          have hpar_e := (hTcompl k).mp hknot
          rcases hk with h | h
          · rw [h] at hpar_e; rcases hpar_e with h1 | h2; exact hp1 h1; exact hp2 h2
          · rw [h] at hpar_e; rcases hpar_e with h1 | h2; exact hp2 h1; exact hp1 h2
        have hh_k := (hhinge_iff _ _).mp (hThinged k hkT)
        have hh_LR : Hinged φ' (ac.C.faceFinset (ac.pts F s) (ac.leftFace u v))
                               (ac.C.faceFinset (ac.pts F s) (ac.rightFace u v)) := by
          rcases hk with h | h <;> rcases ac.leftFace_rightFace_of_edgeIdx k with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · rw [h] at h1 h2; rw [h1, h2]; exact hh_k
          · rw [h] at h1 h2; rw [h1, h2]; exact hinged_symm φ' hh_k
          · rw [h] at h1 h2
            have hL : ac.leftFace u v = ac.C.face2 k := h2
            have hR : ac.rightFace u v = ac.C.face1 k := h1
            rw [hL, hR]; exact hinged_symm φ' hh_k
          · rw [h] at h1 h2
            have hL : ac.leftFace u v = ac.C.face1 k := h2
            have hR : ac.rightFace u v = ac.C.face2 k := h1
            rw [hL, hR]; exact hh_k
        obtain ⟨eu, ev⟩ := ac.hinged_eq_endpoints huv hh_LR
        obtain ⟨huL, hvL⟩ := hasDirEdge_mem (ac.leftFace_hasDirEdge huv)
        obtain ⟨hvR, huR⟩ := hasDirEdge_mem (ac.rightFace_hasDirEdge huv)
        rw [(hΦ_spec _).2.2 u huL, (hΦ_spec _).2.2 u huR] at eu
        rw [(hΦ_spec _).2.2 v hvL, (hΦ_spec _).2.2 v hvR] at ev
        exact ⟨eu, ev⟩ }
  exact ⟨φ', fr, hdev', hhinge_iff, hno', fun i v hv => (hΦ_spec i).2.2 v hv⟩

/-- Pure-kernel check for a 1-literal flat-edge unit clause `[¬ P(z, w)]` (`AsymVar`). -/
@[expose] def checkPolyFlatUnit {C : CapComplex} {nFans : ℕ}
    (varOf : ℕ → Option (AsymVar C nFans))
    (flatEdges : List (Fin C.n × Fin C.n)) : List ℕ → Bool
  | [l0] =>
    if Nat.beq (l0 % 2) 0 then false
    else match varOf (l0 / 2) with
      | some (.varP z w) => inUndirEdges flatEdges z w
      | _ => false
  | _ => false

/-- Pure-kernel original-clause checker for polygonal Strong Cap LRAT: accepts flat-edge unit
clauses `[¬ P(z, w)]` AND all standard `checkOrigClauseAuto` clauses! -/
@[expose] def checkPolyOrigClauseAuto {nFans : ℕ} (C : CapComplex)
    (nbrs : Fin C.n → List (Fin C.n))
    (fanSpecs : Fin nFans → FanSpecData C)
    (varOf : ℕ → Option (AsymVar C nFans))
    (edgeWLo : Fin C.n → Fin C.n → Option (List ℤ))
    (flatEdges : List (Fin C.n × Fin C.n))
    (lits : List ℕ) : Bool :=
  checkPolyFlatUnit varOf flatEdges lits ||
  checkOrigClauseAuto C nbrs fanSpecs varOf edgeWLo lits

/-- Check a range of polygonal Strong Cap original clauses `[start, start + count)`. -/
@[expose] noncomputable def checkPolyOrigRange {nFans : ℕ} (C : CapComplex)
    (nbrs : Fin C.n → List (Fin C.n))
    (fanSpecs : Fin nFans → FanSpecData C)
    (varOf : ℕ → Option (AsymVar C nFans))
    (edgeWLo : Fin C.n → Fin C.n → Option (List ℤ))
    (flatEdges : List (Fin C.n × Fin C.n))
    (clauseDB : ℕ → ℕ) : ℕ → ℕ → Bool
  | _, 0 => true
  | start, count + 1 =>
    checkPolyOrigClauseAuto C nbrs fanSpecs varOf edgeWLo flatEdges (clauseOf clauseDB start) &&
    checkPolyOrigRange C nbrs fanSpecs varOf edgeWLo flatEdges clauseDB (start + 1) count

theorem checkPolyOrigRange_sound {A B edgeScale nFans : ℕ} {hA : 0 < A} {hB : 0 < B}
    {C : CapComplex} {PR : Fin C.n → RawRat × RawRat} {ZR : Fin C.n → RawRat}
    {hden hdist hpos hfdist hshared hopp}
    (gradR : Fin C.faces.length → RawRat × RawRat)
    (nbrs : Fin C.n → List (Fin C.n))
    (leftF : Fin C.n → Fin C.n → Fin C.faces.length)
    (kapR : Fin C.n → RawRat) (kapDen : Fin C.n → ℕ)
    (fanSpecs : Fin nFans → FanSpecData C)
    (varOf : ℕ → Option (AsymVar C nFans))
    (edgeWLo : Fin C.n → Fin C.n → Option (List ℤ))
    (flatEdges : List (Fin C.n × Fin C.n))
    (clauseDB : ℕ → ℕ)
    (hgrad : checkGradsRaw C PR ZR gradR = true)
    (hnbrs : checkNbrs C nbrs = true) (hleftF : checkLeftF C nbrs leftF = true)
    (hkap : checkKappasRaw C gradR nbrs leftF kapR kapDen = true)
    (hscale_pos : 0 < edgeScale)
    (hedgeW : ∀ (x y : Fin C.n) (ws : List ℤ), edgeWLo x y = some ws →
      ws.length = C.n ∧ ∀ z : Fin C.n, C.nRim ≤ z.val → z ≠ x →
        RawRat.leB (ws.getD z.val 0, edgeScale)
          (RawRat.mul (kapR z) (dot2AnisoRaw A B (sub2Raw (PR z) (PR x)) (sub2Raw (PR y) (PR x)))) = true)
    (hfanSpecs : ∀ fi : Fin nFans, checkFanSpecData A B C PR kapR nbrs leftF (fanSpecs fi) = true)
    {par : Fin C.n → Fin C.n} (hrim : C.IsRimForest par)
    (hflat : ∀ e ∈ flatEdges, par e.1 ≠ e.2 ∧ par e.2 ≠ e.1)
    (hnoA : ¬ ∃ x : Fin C.n, C.nRim ≤ x.val ∧
      0 < (ofAnisoRatCap A B hA hB C PR ZR hden hdist hpos hfdist hshared hopp).edgeScoreLin par x)
    (hnoB : ¬ ∃ spec : (ofAnisoRatCap A B hA hB C PR ZR hden hdist hpos hfdist hshared hopp).VertexFanSpec,
      spec.HasOverlapCone par) :
    ∀ (count start : ℕ),
      checkPolyOrigRange C nbrs fanSpecs varOf edgeWLo flatEdges clauseDB start count = true →
      ∀ j, start ≤ j → j < start + count →
        ClauseTrue (valOfAsymForest C fanSpecs varOf par) (clauseOf clauseDB j) := by
  intro count
  induction count with
  | zero => intro start _ j h1 h2; omega
  | succ count ih =>
    intro start hc j h1 h2
    unfold checkPolyOrigRange at hc
    simp only [Bool.and_eq_true] at hc
    rcases Nat.eq_or_lt_of_le h1 with rfl | hlt
    · unfold checkPolyOrigClauseAuto at hc
      rcases Bool.or_eq_true _ _ |>.mp hc.1 with hfu | hauto
      · cases hcl : clauseOf clauseDB start with
        | nil => rw [hcl] at hfu; cases hfu
        | cons l0 tl =>
          cases tl with
          | cons _ _ => rw [hcl] at hfu; cases hfu
          | nil =>
            rw [hcl] at hfu
            unfold checkPolyFlatUnit at hfu
            dsimp only at hfu
            split_ifs at hfu with hmod
            cases hv : varOf (l0 / 2) with
            | none => rw [hv] at hfu; cases hfu
            | some av =>
              rw [hv] at hfu
              cases av with
              | varD _ _ => cases hfu
              | varPA _ => cases hfu
              | varFA _ _ => cases hfu
              | varP z w =>
                obtain ⟨e, he, heq⟩ := List.any_eq_true.mp hfu
                simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at heq
                have hne : par z ≠ w := by
                  rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                  · exact (hflat e he).1
                  · exact (hflat e he).2
                refine ⟨l0, by simp, ?_⟩
                unfold LitTrue valOfAsymForest
                have hne0 : l0 % 2 ≠ 0 := fun h => hmod (Nat.beq_eq.mpr h)
                rw [hv, decide_eq_false hne0]
                simp [evalAsymVar, hne]
      · exact checkOrigClauseAuto_sound gradR nbrs leftF kapR kapDen fanSpecs varOf edgeWLo
          hgrad hnbrs hleftF hkap hscale_pos hedgeW hfanSpecs hrim hnoA hnoB _ hauto
    · exact ih (start + 1) hc.2 j (by omega) (by omega)

/-- Pure-kernel check that every polygon `P ∈ capPolys` on Strong Cap 0 is exact-ℚ coplanar with
gradient `polyGrad p` and strictly convex on every fan triple `(P[0], P[a], P[b])` (`1 ≤ a < b < k`). -/
@[expose] def checkCap0PolysGeomRaw (C : CapComplex)
    (PR : Fin C.n → RawRat × RawRat) (ZR : Fin C.n → RawRat)
    (capPolys : List (List (Fin C.n)))
    (polyGrad : Fin capPolys.length → RawRat × RawRat) : Bool :=
  (List.finRange capPolys.length).all fun p =>
    let P := capPolys[p]
    let g := polyGrad p
    if h3 : 3 ≤ P.length then
      let v0 := P[0]'(by omega)
      decide (0 < g.1.2 ∧ 0 < g.2.2) &&
      P.all (fun v =>
        RawRat.eqB (RawRat.sub (ZR v) (ZR v0))
          (RawRat.add (RawRat.mul g.1 (RawRat.sub (PR v).1 (PR v0).1))
                      (RawRat.mul g.2 (RawRat.sub (PR v).2 (PR v0).2)))) &&
      (List.range P.length).all fun a =>
        (List.range P.length).all fun b =>
          if h : 1 ≤ a ∧ a < b ∧ b < P.length then
            (det2Raw (PR v0) (PR (P[a]'(by omega))) (PR (P[b]'h.2.2))).pos
          else true
    else false

/-- Soundness of `checkCap0PolysGeomRaw`: produces `CapPolysPlanarConvex` in `CapFrame.vertical`
for ALL `s : ℝ`! -/
theorem capPolysPlanarConvex_of_checkCap0PolysGeomRaw {C : CapComplex}
    {PR : Fin C.n → RawRat × RawRat} {ZR : Fin C.n → RawRat}
    (hden : checkRawDenPos PR ZR = true)
    {capPolys : List (List (Fin C.n))}
    (polyGrad : Fin capPolys.length → RawRat × RawRat)
    (hgeom : checkCap0PolysGeomRaw C PR ZR capPolys polyGrad = true)
    (s : ℝ) :
    CapPolysPlanarConvex
      (fun v => CapFrame.vertical.embed s (anisoRawToE2 1 1 (PR v)) (ZR v).toR) capPolys := by
  have hden' : ∀ v : Fin C.n, 0 < (PR v).1.2 ∧ 0 < (PR v).2.2 ∧ 0 < (ZR v).2 := fun v =>
    of_decide_eq_true (List.all_eq_true.mp hden v (List.mem_finRange v))
  intro p h3
  let P := capPolys[p]
  have hPlen : P.length = capPolys[p].length := rfl
  set v0 := P[0]'(by omega)
  set gx := (polyGrad p).1.toR
  set gy := (polyGrad p).2.toR
  have hp := List.all_eq_true.mp hgeom p (List.mem_finRange p)
  dsimp only at hp
  simp only [h3, ↓reduceDIte] at hp
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hp
  obtain ⟨⟨⟨hg1, hg2⟩, hcoplR⟩, hdetR⟩ := hp
  have hpts_eq : ∀ v : Fin C.n,
      CapFrame.vertical.embed s (anisoRawToE2 1 1 (PR v)) (ZR v).toR =
        mkE3 (PR v).1.toR (PR v).2.toR (s * (ZR v).toR) := by
    intro v; rw [E3_ext_iff]
    refine ⟨?_, ?_, ?_⟩ <;>
      simp [CapFrame.vertical, CapFrame.embed, anisoRawToE2, e₃,
        mkE2_apply_zero, mkE2_apply_one, mkE3_zero, mkE3_one, mkE3_two]
  have hz_eq : ∀ v ∈ P,
      (ZR v).toR - (ZR v0).toR =
        gx * ((PR v).1.toR - (PR v0).1.toR) + gy * ((PR v).2.toR - (PR v0).2.toR) := by
    intro v hv
    have h := RawRat.eqB_sound (hcoplR v hv)
    rw [RawRat.toR_sub (hden' v).2.2 (hden' v0).2.2,
        RawRat.toR_add (Nat.mul_pos hg1 (Nat.mul_pos (hden' v).1 (hden' v0).1))
          (Nat.mul_pos hg2 (Nat.mul_pos (hden' v).2.1 (hden' v0).2.1)),
        RawRat.toR_mul, RawRat.toR_mul,
        RawRat.toR_sub (hden' v).1 (hden' v0).1,
        RawRat.toR_sub (hden' v).2.1 (hden' v0).2.1] at h
    exact h
  refine ⟨mkE3 (-s * gx) (-s * gy) 1, ?_, ?_, ?_⟩
  · intro h0; have := congrArg (· 2) h0; simp [mkE3_two] at this
  · intro v hv
    dsimp only
    rw [hpts_eq v, hpts_eq v0, inner_E3]
    simp only [PiLp.sub_apply, mkE3_zero, mkE3_one, mkE3_two]
    have := hz_eq v hv; linear_combination s * this
  · intro a b ha hab hb
    dsimp only
    rw [hpts_eq, hpts_eq, hpts_eq, inner_E3]
    simp only [crossR_zero, crossR_one, crossR_two, PiLp.sub_apply, mkE3_zero, mkE3_one, mkE3_two]
    have hza := hz_eq (P[a]'(by omega)) (List.getElem_mem _)
    have hzb := hz_eq (P[b]'hb) (List.getElem_mem _)
    have hd := hdetR a (List.mem_range.mpr (by omega)) b (List.mem_range.mpr hb)
    have hcond : 1 ≤ a ∧ a < b ∧ b < capPolys[p].length := ⟨ha, hab, hb⟩
    rw [dite_eq_left_of_eq_true (eq_true hcond)] at hd
    have hdet_pos := RawRat.pos_sound hd
    rw [det2Raw_toR (hden' _).1 (hden' _).2.1 (hden' _).1 (hden' _).2.1
      (hden' _).1 (hden' _).2.1] at hdet_pos
    have hfac :
        (-s * gx) * (((PR (P[a]'(by omega))).2.toR - (PR v0).2.toR) * (s * (ZR (P[b]'hb)).toR - s * (ZR v0).toR) -
                     (s * (ZR (P[a]'(by omega))).toR - s * (ZR v0).toR) * ((PR (P[b]'hb)).2.toR - (PR v0).2.toR)) +
        (-s * gy) * ((s * (ZR (P[a]'(by omega))).toR - s * (ZR v0).toR) * ((PR (P[b]'hb)).1.toR - (PR v0).1.toR) -
                     ((PR (P[a]'(by omega))).1.toR - (PR v0).1.toR) * (s * (ZR (P[b]'hb)).toR - s * (ZR v0).toR)) +
        1 * (((PR (P[a]'(by omega))).1.toR - (PR v0).1.toR) * ((PR (P[b]'hb)).2.toR - (PR v0).2.toR) -
             ((PR (P[a]'(by omega))).2.toR - (PR v0).2.toR) * ((PR (P[b]'hb)).1.toR - (PR v0).1.toR)) =
        (s ^ 2 * gx ^ 2 + s ^ 2 * gy ^ 2 + 1) *
          (((PR (P[a]'(by omega))).1.toR - (PR v0).1.toR) * ((PR (P[b]'hb)).2.toR - (PR v0).2.toR) -
           ((PR (P[a]'(by omega))).2.toR - (PR v0).2.toR) * ((PR (P[b]'hb)).1.toR - (PR v0).1.toR)) := by
      have h1 : s * (ZR (P[a]'(by omega))).toR - s * (ZR v0).toR =
          s * (gx * ((PR (P[a]'(by omega))).1.toR - (PR v0).1.toR) +
               gy * ((PR (P[a]'(by omega))).2.toR - (PR v0).2.toR)) := by linarith [congrArg (s * ·) hza]
      have h2 : s * (ZR (P[b]'hb)).toR - s * (ZR v0).toR =
          s * (gx * ((PR (P[b]'hb)).1.toR - (PR v0).1.toR) +
               gy * ((PR (P[b]'hb)).2.toR - (PR v0).2.toR)) := by linarith [congrArg (s * ·) hzb]
      rw [h1, h2]; ring
    rw [hfac]
    have hpos_fac : 0 < s ^ 2 * gx ^ 2 + s ^ 2 * gy ^ 2 + 1 := by
      nlinarith [sq_nonneg (s * gx), sq_nonneg (s * gy)]
    exact mul_pos hpos_fac hdet_pos

/-- **Master Polygonal Strong-Cap Asymptotic Non-Unfoldability Theorem:**
If every rim-rooted spanning forest `par` avoiding `flatEdges` is refuted by Mode A + Mode B
via a chunked pure-RUP LRAT proof, then there exists `s₀ > 0` such that for ALL `0 < s ≤ s₀`,
`capPolyFinsets (ac.pts F s) capPolys` admits NO `IsNet`! -/
theorem polygonal_asymptotic_cap_no_isNet_of_chunked_lrat (ac : AsymptoticCap) (F : CapFrame)
    (capPolys : List (List (Fin ac.C.n)))
    (owner : ac.C.FaceIdx → Fin capPolys.length)
    (flatEdges : List (Fin ac.C.n × Fin ac.C.n))
    (hcomb : checkPolygonalCapComb ac.C capPolys owner flatEdges = true)
    (hgeom : ∀ s : ℝ, 0 < s → CapPolysPlanarConvex (ac.pts F s) capPolys)
    (val : (Fin ac.C.n → Fin ac.C.n) → ℕ → Bool)
    (clauseDB : ℕ → ℕ) (nOrig nTotal : ℕ) (hnTotal : 0 < nTotal)
    (hOrig : ∀ par : Fin ac.C.n → Fin ac.C.n, ac.C.IsRimForest par →
      (∀ e ∈ flatEdges, par e.1 ≠ e.2 ∧ par e.2 ≠ e.1) →
      (¬ ∃ x : Fin ac.C.n, ac.C.nRim ≤ x.val ∧ 0 < ac.edgeScoreLin par x) →
      (¬ ∃ spec : ac.VertexFanSpec, spec.HasOverlapCone par) →
      ∀ j < nOrig, ClauseTrue (val par) (clauseOf clauseDB j))
    (hReplay : ∀ (ν : ℕ → Bool),
      (∀ j < nOrig, ClauseTrue ν (clauseOf clauseDB j)) →
      ∀ j < nTotal, ClauseTrue ν (clauseOf clauseDB j))
    (hEmpty : clauseOf clauseDB (nTotal - 1) = []) :
    ∃ s₀ : ℝ, 0 < s₀ ∧ ∀ s : ℝ, 0 < s → s ≤ s₀ →
      ∀ φ : Finset E3 → E3 → E2, ¬ IsNet (capPolyFinsets (ac.pts F s) capPolys) φ := by
  classical
  have hwit : ∀ par : Fin ac.C.n → Fin ac.C.n, ac.C.IsRimForest par →
      (∀ e ∈ flatEdges, par e.1 ≠ e.2 ∧ par e.2 ≠ e.1) →
      (∃ x : Fin ac.C.n, ac.C.nRim ≤ x.val ∧ 0 < ac.edgeScoreLin par x) ∨
      (∃ spec : ac.VertexFanSpec, spec.HasOverlapCone par) := by
    intro par hrim hflat
    by_contra hnone
    push Not at hnone
    have h0 := hOrig par hrim hflat
      (fun ⟨x, hx, hs⟩ => not_le.mpr hs (hnone.1 x hx))
      (fun ⟨spec, hc⟩ => hnone.2 spec hc)
    have hlast := hReplay (val par) h0 (nTotal - 1) (by omega)
    rw [hEmpty] at hlast
    exact clauseTrue_nil hlast
  have hper : ∀ par : Fin ac.C.n → Fin ac.C.n,
      ∃ s_p : ℝ, 0 < s_p ∧
        (ac.C.IsRimForest par →
          (∀ e ∈ flatEdges, par e.1 ≠ e.2 ∧ par e.2 ≠ e.1) →
          ∀ {s : ℝ}, 0 < s → s ≤ s_p →
            ∀ {φ' : Finset E3 → E3 → E2} (fr : CapFrames ac (s ^ 2) par),
              (∀ i : ac.C.FaceIdx, ∀ v : Fin ac.C.n, memFace v ac.C.faces[i] →
                φ' (ac.C.faceFinset (ac.pts F s) i) (ac.pts F s v) = fr.X i (ac.P v)) →
              Overlaps (ac.capFaceFinsets F s) φ') := by
    intro par
    by_cases hcond : ac.C.IsRimForest par ∧ ∀ e ∈ flatEdges, par e.1 ≠ e.2 ∧ par e.2 ≠ e.1
    · rcases hwit par hcond.1 hcond.2 with ⟨x, hx, hscore⟩ | ⟨spec, r₁, hr₁, r₂, hr₂, hd12, hd1D, hdD2⟩
      · refine ⟨ac.modeAThreshold (ac.edgeScoreLin par x), ac.modeAThreshold_pos hscore, ?_⟩
        intro _ _ s hs0 hs φ' fr hmatch
        have ht_le : s ^ 2 ≤ (ac.modeAThreshold (ac.edgeScoreLin par x)) ^ 2 := pow_le_pow_left₀ hs0.le hs 2
        have hinter := ac.modeA_frames_overlap fr (sq_pos_of_pos hs0) hcond.1 hx hscore le_rfl ht_le
        exact ac.overlaps_of_frames_inter hmatch (ac.leftFace_ne_rightFace (hcond.1.2.1 x hx)).symm hinter
      · set m := min (det2 0 r₁ (spec.disp par)) (det2 0 (spec.disp par) r₂)
        have hm : 0 < m := lt_min hd1D hdD2
        refine ⟨ac.modeBThreshold (det2 0 r₁ r₂) m, ac.modeBThreshold_pos hd12 hm, ?_⟩
        intro _ _ s hs0 hs φ' fr hmatch
        have ht_le : s ^ 2 ≤ (ac.modeBThreshold (det2 0 r₁ r₂) m) ^ 2 := pow_le_pow_left₀ hs0.le hs 2
        have hcone : spec.HasOverlapConeMargin par (det2 0 r₁ r₂) m :=
          ⟨r₁, hr₁, r₂, hr₂, le_rfl, min_le_left _ _, min_le_right _ _⟩
        have hinter := ac.modeB_frames_overlap fr (sq_pos_of_pos hs0) hcond.1 spec hd12 hm hcone ht_le
        exact ac.overlaps_of_frames_inter hmatch spec.hf_ne hinter
    · exact ⟨1, one_pos, fun h1 h2 => absurd ⟨h1, h2⟩ hcond⟩
  let thresh : (Fin ac.C.n → Fin ac.C.n) → ℝ := fun par => (hper par).choose
  have hne : (Finset.univ : Finset (Fin ac.C.n → Fin ac.C.n)).Nonempty := ⟨id, Finset.mem_univ _⟩
  let s₀ : ℝ := Finset.univ.inf' hne thresh
  have hs₀ : 0 < s₀ := (Finset.lt_inf'_iff hne).mpr fun par _ => (hper par).choose_spec.1
  refine ⟨s₀, hs₀, fun s hs0 hs φ hnet => ?_⟩
  obtain ⟨ψ, par, T, hdevψ, hnoψ, hrim, _, hTconn, hTcard, hThinged, hTcompl, hflat⟩ :=
    triDevOfPoly ac.C (ac.pts F s) capPolys owner flatEdges (ac.pts_inj F s) (ac.faceFinset_inj F s)
      hcomb (hgeom s hs0) φ hnet
  obtain ⟨φ', fr, _, _, hno', hmatch⟩ :=
    exists_frames_of_nonoverlapping_of_dual_tree ac F hs0 ψ par T hdevψ hnoψ
      hrim hTconn hTcard hThinged hTcompl
  have hs_par : s ≤ thresh par := le_trans hs (Finset.inf'_le thresh (Finset.mem_univ par))
  exact hno' ((hper par).choose_spec.2 hrim hflat hs0 hs_par fr hmatch)

/-! ## Section 3: Polygonal Weak Cap `Ival P` Continuity + Flat-Edge LRAT Bridge -/

/-- Pure-kernel check for a 1-literal flat-edge unit clause `[¬ P(z, w)]` (`WeakVar`). -/
@[expose] def checkPolyWeakFlatUnit {C : CapComplex}
    (varOf : ℕ → Option (WeakVar C))
    (flatEdges : List (Fin C.n × Fin C.n)) : List ℕ → Bool
  | [l0] =>
    if Nat.beq (l0 % 2) 0 then false
    else match varOf (l0 / 2) with
      | some (.varP z w) => inUndirEdges flatEdges z w
      | _ => false
  | _ => false

/-- Pure-kernel original-clause checker for polygonal Weak Cap LRAT: accepts flat-edge unit
clauses `[¬ P(z, w)]` AND all standard `checkWeakOrigClause` clauses! -/
@[expose] def checkPolyWeakOrigClause {P : ℕ} (C : CapComplex)
    (nbrs : Fin C.n → List (Fin C.n))
    (varOf : ℕ → Option (WeakVar C))
    (certs : List (WeakPathCert P C))
    (flatEdges : List (Fin C.n × Fin C.n))
    (lits : List ℕ) : Bool :=
  checkPolyWeakFlatUnit varOf flatEdges lits ||
  checkWeakOrigClause C nbrs varOf certs lits

/-- Check all polygonal Weak Cap original clauses `[start, start + count)`. -/
@[expose] noncomputable def checkPolyWeakOrigRange {P : ℕ} (C : CapComplex)
    (nbrs : Fin C.n → List (Fin C.n))
    (varOf : ℕ → Option (WeakVar C))
    (certs : List (WeakPathCert P C))
    (flatEdges : List (Fin C.n × Fin C.n))
    (clauseDB : ℕ → ℕ) : ℕ → ℕ → Bool
  | _, 0 => true
  | start, count + 1 =>
    checkPolyWeakOrigClause C nbrs varOf certs flatEdges (clauseOf clauseDB start) &&
    checkPolyWeakOrigRange C nbrs varOf certs flatEdges clauseDB (start + 1) count

theorem checkPolyWeakOrigRange_sound {P : ℕ} {C : CapComplex}
    {nbrs : Fin C.n → List (Fin C.n)}
    (hnbrs : ∀ v : Fin C.n, ∀ w : Fin C.n, primalAdj C.intEdges v w → w ∈ nbrs v)
    {varOf : ℕ → Option (WeakVar C)} {certs : List (WeakPathCert P C)}
    {flatEdges : List (Fin C.n × Fin C.n)} {clauseDB : ℕ → ℕ}
    {par : Fin C.n → Fin C.n} (hrim : C.IsRimForest par)
    (hflat : ∀ e ∈ flatEdges, par e.1 ≠ e.2 ∧ par e.2 ≠ e.1)
    (hpaths : ∀ cert ∈ certs, ∃ e ∈ weakPathEdges cert,
      (C.nRim ≤ e.1.val ∧ par e.1 = e.2) ∨ (C.nRim ≤ e.2.val ∧ par e.2 = e.1)) :
    ∀ (start count : ℕ),
      checkPolyWeakOrigRange C nbrs varOf certs flatEdges clauseDB start count = true →
      ∀ j, start ≤ j → j < start + count →
        ClauseTrue (valOfWeakForest C varOf par) (clauseOf clauseDB j)
  | _, 0, _, _, h1, h2 => by omega
  | start, count + 1, hc, j, h1, h2 => by
    unfold checkPolyWeakOrigRange at hc
    simp only [Bool.and_eq_true] at hc
    by_cases hj : j = start
    · subst hj
      unfold checkPolyWeakOrigClause at hc
      rcases Bool.or_eq_true _ _ |>.mp hc.1 with hfu | hwk
      · cases hcl : clauseOf clauseDB j with
        | nil => rw [hcl] at hfu; cases hfu
        | cons l0 tl =>
          cases tl with
          | cons _ _ => rw [hcl] at hfu; cases hfu
          | nil =>
            rw [hcl] at hfu
            unfold checkPolyWeakFlatUnit at hfu
            dsimp only at hfu
            split_ifs at hfu with hmod
            cases hv : varOf (l0 / 2) with
            | none => rw [hv] at hfu; cases hfu
            | some av =>
              rw [hv] at hfu
              cases av with
              | varD _ _ => cases hfu
              | varP z w =>
                obtain ⟨e, he, heq⟩ := List.any_eq_true.mp hfu
                simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at heq
                have hne : par z ≠ w := by
                  rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                  · exact (hflat e he).1
                  · exact (hflat e he).2
                refine ⟨l0, by simp, ?_⟩
                unfold LitTrue valOfWeakForest
                have hne0 : l0 % 2 ≠ 0 := fun h => hmod (Nat.beq_eq.mpr h)
                rw [hv, decide_eq_false hne0]
                simp [evalWeakVar, hne]
      · exact checkWeakOrigRange_sound hnbrs hrim hpaths j 1
          (by simp [checkWeakOrigRange, hwk]) j le_rfl (by omega)
    · exact checkPolyWeakOrigRange_sound hnbrs hrim hflat hpaths (start + 1) count hc.2 j
        (by omega) (by omega)

/-- **Polygonal Weak-Cap Parametric Non-Unfoldability Theorem (`polygonal_weakCap_no_isNet_near_zero`):**
Given a fan-triangulated polygonal weak cap `(C, capPolys, owner, flatEdges)` with continuous
vertex family `pts : ℝ → Fin C.n → E3` satisfying `CapPolysPlanarConvex (pts s) capPolys` near `0`,
`Ival P` enclosures at `s = 0` passing `checkWeakGeomBasic`, overlapping `WeakPathCert`s all passing
`checkWeakPathCert`, and a pure-RUP LRAT refutation (including flat-edge unit clauses),
there exists `s_w > 0` such that for ALL `s ∈ [0, s_w]`, `capPolyFinsets (pts s) capPolys`
admits NO `IsNet`! -/
theorem polygonal_weakCap_no_isNet_near_zero {P : ℕ} (C : CapComplex)
    (pts : ℝ → Fin C.n → E3) (hcont : ∀ v : Fin C.n, ContinuousAt (fun s => pts s v) 0)
    (ptsI : Fin C.n → Pt3I P) (dist3I : Fin C.n → Fin C.n → Ival P)
    (hpts0 : ∀ v : Fin C.n, Mem3 P (pts 0 v) (ptsI v))
    (capPolys : List (List (Fin C.n)))
    (owner : C.FaceIdx → Fin capPolys.length)
    (flatEdges : List (Fin C.n × Fin C.n))
    (hcomb : checkPolygonalCapComb C capPolys owner flatEdges = true)
    (hgeom : ∃ s_g > 0, ∀ s : ℝ, 0 ≤ s → s ≤ s_g → CapPolysPlanarConvex (pts s) capPolys)
    (hbasic : checkWeakGeomBasic C ptsI dist3I = true)
    (hfdist : checkCapFacesDistinct C = true)
    (nbrs : Fin C.n → List (Fin C.n)) (hnbrs : checkWeakNbrs C nbrs = true)
    (varOf : ℕ → Option (WeakVar C))
    (certs : List (WeakPathCert P C))
    (hcerts : ∀ cert ∈ certs, checkWeakPathCert C ptsI dist3I cert = true)
    (clauseDB : ℕ → ℕ) (nOrig nTotal : ℕ) (hnTotal : 0 < nTotal)
    (hOrig : checkPolyWeakOrigRange C nbrs varOf certs flatEdges clauseDB 0 nOrig = true)
    (hReplay : ∀ (ν : ℕ → Bool),
      (∀ j < nOrig, ClauseTrue ν (clauseOf clauseDB j)) →
      ∀ j < nTotal, ClauseTrue ν (clauseOf clauseDB j))
    (hEmpty : clauseOf clauseDB (nTotal - 1) = []) :
    ∃ s_w > 0, ∀ s : ℝ, 0 ≤ s → s ≤ s_w →
      ∀ φ : Finset E3 → E3 → E2, ¬ IsNet (capPolyFinsets (pts s) capPolys) φ := by
  classical
  have hdist0 : ∀ u v : Fin C.n, u ≠ v → pts 0 u ≠ pts 0 v := by
    unfold checkWeakGeomBasic at hbasic
    simp only [Bool.and_eq_true, List.all_eq_true] at hbasic
    intro u v hne
    rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt | hlt
    · have h := hbasic.1.1 u (List.mem_finRange u) v (List.mem_finRange v)
      simp only [hlt, ↓reduceIte] at h
      exact ne_of_disjoint3I (hpts0 u) (hpts0 v) h
    · have h := hbasic.1.1 v (List.mem_finRange v) u (List.mem_finRange u)
      simp only [hlt, ↓reduceIte] at h
      exact (ne_of_disjoint3I (hpts0 v) (hpts0 u) h).symm
  have hpair_dist : ∀ p : Fin C.n × Fin C.n, p.1 ≠ p.2 →
      ∃ s_d > 0, ∀ s, 0 ≤ s → s ≤ s_d → pts s p.1 ≠ pts s p.2 := by
    intro ⟨u, v⟩ hne
    have hpos : 0 < dist (pts 0 u) (pts 0 v) := dist_pos.mpr (hdist0 u v hne)
    obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff.mp
      (((hcont u).dist (hcont v)).eventually (isOpen_Ioi.mem_nhds hpos))
    refine ⟨ε / 2, by positivity, fun s hs0 hs heq => ?_⟩
    have hlt := hb (by rw [Real.dist_eq, sub_zero, abs_of_nonneg hs0]; linarith)
    rw [heq, dist_self] at hlt; exact lt_irrefl 0 hlt
  have hcerts_near : ∀ (k : Fin certs.length),
      ∃ s_p > 0, ∀ s, 0 ≤ s → s ≤ s_p →
        ∀ (ψ : Finset E3 → E3 → E2) (par : Fin C.n → Fin C.n) (T : Finset C.EdgeIdx),
          Function.Injective (C.faceFinset (pts s)) →
          IsDevelopment (C.faceFinsets (pts s)) ψ →
          ¬ Overlaps (C.faceFinsets (pts s)) ψ →
          C.IsRimForest par →
          (∀ k ∈ T, Hinged ψ (C.faceFinset (pts s) (C.face1 k)) (C.faceFinset (pts s) (C.face2 k))) →
          (∀ k : C.EdgeIdx, k ∉ T ↔ par C.intEdges[k].1 = C.intEdges[k].2 ∨ par C.intEdges[k].2 = C.intEdges[k].1) →
          ∃ e ∈ weakPathEdges certs[k],
            (C.nRim ≤ e.1.val ∧ par e.1 = e.2) ∨ (C.nRim ≤ e.2.val ∧ par e.2 = e.1) := fun k =>
    weakPathCert_sound_near_zero C pts hcont ptsI dist3I hpts0 hbasic certs[k]
      (hcerts certs[k] (List.getElem_mem k.isLt))
  have hne_vv : (Finset.univ : Finset (Fin C.n × Fin C.n)).Nonempty :=
    ⟨(⟨0, by have := C.nRim_ge; have := C.nRim_le; omega⟩,
      ⟨0, by have := C.nRim_ge; have := C.nRim_le; omega⟩), Finset.mem_univ _⟩
  let s_d_fn : Fin C.n × Fin C.n → ℝ := fun p =>
    if h : p.1 ≠ p.2 then (hpair_dist p h).choose else 1
  let s_d : ℝ := Finset.univ.inf' hne_vv s_d_fn
  have hs_d_pos : 0 < s_d := (Finset.lt_inf'_iff hne_vv).mpr fun p _ => by
    dsimp only [s_d_fn]; split_ifs with h; exact (hpair_dist p h).choose_spec.1; exact one_pos
  have hex_sc : ∃ s_c > 0, ∀ (k : Fin certs.length), s_c ≤ (hcerts_near k).choose := by
    by_cases hne : (Finset.univ : Finset (Fin certs.length)).Nonempty
    · refine ⟨Finset.univ.inf' hne fun k => (hcerts_near k).choose,
        (Finset.lt_inf'_iff hne).mpr fun k _ => (hcerts_near k).choose_spec.1,
        fun k => Finset.inf'_le (fun k => (hcerts_near k).choose) (Finset.mem_univ k)⟩
    · refine ⟨1, one_pos, fun k => (hne ⟨k, Finset.mem_univ k⟩).elim⟩
  obtain ⟨s_c, hs_c_pos, hs_c_le⟩ := hex_sc
  obtain ⟨s_g, hs_g_pos, hgeom_ok⟩ := hgeom
  refine ⟨min s_d (min s_c s_g), lt_min hs_d_pos (lt_min hs_c_pos hs_g_pos), fun s hs0 hs φ hnet => ?_⟩
  have hpts_inj : Function.Injective (pts s) := by
    intro u v huv; by_contra hne
    have hle : s ≤ (hpair_dist (u, v) hne).choose := by
      have h1 := Finset.inf'_le s_d_fn (Finset.mem_univ (u, v))
      dsimp only [s_d_fn] at h1; rw [dite_eq_left_of_eq_true (eq_true hne)] at h1
      exact le_trans (le_trans hs (min_le_left _ _)) h1
    exact (hpair_dist (u, v) hne).choose_spec.2 s hs0 hle huv
  have hface_inj : Function.Injective (C.faceFinset (pts s)) := by
    intro fi fj hEq
    apply capFacesDistinct_sound C hfdist fi fj
    have himg : ({C.faces[fi].1, C.faces[fi].2.1, C.faces[fi].2.2} : Finset (Fin C.n)).image (pts s) =
        ({C.faces[fj].1, C.faces[fj].2.1, C.faces[fj].2.2} : Finset (Fin C.n)).image (pts s) := by
      simpa only [CapComplex.faceFinset, Finset.image_insert, Finset.image_singleton] using hEq
    exact Finset.image_injective hpts_inj himg
  obtain ⟨ψ, par, T, hdevψ, hnoψ, hrim, _, _, _, hhinged, hcompl, hflat⟩ :=
    triDevOfPoly C (pts s) capPolys owner flatEdges hpts_inj hface_inj hcomb
      (hgeom_ok s hs0 (le_trans (le_trans hs (min_le_right _ _)) (min_le_right _ _))) φ hnet
  have hpaths_ok : ∀ cert ∈ certs, ∃ e ∈ weakPathEdges cert,
      (C.nRim ≤ e.1.val ∧ par e.1 = e.2) ∨ (C.nRim ≤ e.2.val ∧ par e.2 = e.1) := by
    intro cert hc
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hc
    exact (hcerts_near ⟨k, hk⟩).choose_spec.2 s hs0
      (le_trans (le_trans hs (le_trans (min_le_right _ _) (min_le_left _ _))) (hs_c_le ⟨k, hk⟩))
      ψ par T hface_inj hdevψ hnoψ hrim hhinged hcompl
  have hOrig_sat : ∀ j < nOrig, ClauseTrue (valOfWeakForest C varOf par) (clauseOf clauseDB j) :=
    fun j hj => checkPolyWeakOrigRange_sound (checkWeakNbrs_sound hnbrs) hrim hflat hpaths_ok 0 nOrig hOrig j
      (Nat.zero_le j) (by omega)
  have hlast := hReplay (valOfWeakForest C varOf par) hOrig_sat (nTotal - 1) (by omega)
  rw [hEmpty] at hlast
  exact clauseTrue_nil hlast

end Durer.AsymptoticCapBridge

end
