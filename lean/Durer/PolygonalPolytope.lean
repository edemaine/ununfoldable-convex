module

public import Durer.PolygonalDefs
public import Durer.Polytope

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

public section

/-!
# Polygonal Convex Polytope Verification Engine (`Durer.PolygonalPolytope`)

Generic, zero-`sorry`, zero-`native_decide` verification machinery for arbitrary strictly convex
3D polygonal polyhedra (triangles, quadrilaterals, pentagons, or arbitrary `k`-gons):
1. Cross-product / collinearity algebra (`crossR_crossR`, `not_collinear_of_crossR_ne`,
   `crossR_ne_zero_of_not_collinear`, `eq_smul_of_crossR_eq_zero`).
2. Planar polygon isometric placement (`placePlane`) and connected development existence
   (`exists_connected_development_of_dual_connected_planar`) for arbitrary planar facets.
3. Half-space intersection, extreme points, `IsConvexPolytope`, exact facet set identification
   (`facets M.vertSet = M.polyFinsets polys`), and exact facet count `(facets M.vertSet).card = polys.length`.
-/

namespace Durer

/-! ## Section 1: Cross-Product & Collinearity Algebra in `E3` -/

/-- Vector triple product identity (BAC-CAB) in `E3`. -/
lemma crossR_crossR (u v m : E3) :
    crossR (crossR u v) m = inner ℝ u m • v - inner ℝ v m • u := by
  rw [E3_ext_iff]
  refine ⟨?_, ?_, ?_⟩ <;>
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, crossR_zero, crossR_one, crossR_two,
      inner_E3] <;> ring

/-- If `a ≠ 0` and `crossR a b = 0`, then `b = (⟪b, a⟫ / ‖a‖²) • a`. -/
lemma eq_smul_of_crossR_eq_zero {a b : E3} (ha : a ≠ 0) (h0 : crossR a b = 0) :
    b = (inner ℝ b a / ‖a‖ ^ 2) • a := by
  have hnsq : ‖a‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr ha)
  have hnsq' : a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2 ≠ 0 := by rw [← norm_sq_E3]; exact hnsq
  have hc0 : a 1 * b 2 - a 2 * b 1 = 0 := by simpa [crossR_zero] using congrArg (· 0) h0
  have hc1 : a 2 * b 0 - a 0 * b 2 = 0 := by simpa [crossR_one] using congrArg (· 1) h0
  have hc2 : a 0 * b 1 - a 1 * b 0 = 0 := by simpa [crossR_two] using congrArg (· 2) h0
  rw [E3_ext_iff]
  refine ⟨?_, ?_, ?_⟩
  · simp only [PiLp.smul_apply, smul_eq_mul, inner_E3, norm_sq_E3]
    field_simp [hnsq']
    linear_combination a 2 * hc1 - a 1 * hc2
  · simp only [PiLp.smul_apply, smul_eq_mul, inner_E3, norm_sq_E3]
    field_simp [hnsq']
    linear_combination a 0 * hc2 - a 2 * hc0
  · simp only [PiLp.smul_apply, smul_eq_mul, inner_E3, norm_sq_E3]
    field_simp [hnsq']
    linear_combination a 1 * hc0 - a 0 * hc1

/-- Nonzero cross product implies non-collinearity in `E3`. -/
lemma not_collinear_of_crossR_ne {p q r : E3} (h : crossR (q - p) (r - p) ≠ 0) :
    ¬ Collinear ℝ ({p, q, r} : Set E3) := by
  intro hcol
  rw [collinear_iff_of_mem (by simp : p ∈ ({p, q, r} : Set E3))] at hcol
  obtain ⟨v, hv⟩ := hcol
  obtain ⟨r1, hr1⟩ := hv q (by simp)
  obtain ⟨r2, hr2⟩ := hv r (by simp)
  have hqp : q - p = r1 • v := by rw [hr1, vadd_eq_add]; abel
  have hrp : r - p = r2 • v := by rw [hr2, vadd_eq_add]; abel
  apply h
  rw [hqp, hrp, crossR_smul_left, crossR_smul_right, crossR_self, smul_zero, smul_zero]

/-- Non-collinearity of `{p, q, r}` implies `crossR (q - p) (r - p) ≠ 0`. -/
lemma crossR_ne_zero_of_not_collinear {p q r : E3} (h : ¬ Collinear ℝ ({p, q, r} : Set E3)) :
    crossR (q - p) (r - p) ≠ 0 := by
  intro h0
  apply h
  rw [collinear_iff_of_mem (by simp : p ∈ ({p, q, r} : Set E3))]
  by_cases hqp : q - p = 0
  · refine ⟨r - p, fun x hx => ?_⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl
    · exact ⟨0, by simp⟩
    · exact ⟨0, by simp [sub_eq_zero.mp hqp]⟩
    · exact ⟨1, by simp [vadd_eq_add]⟩
  · have hpar := eq_smul_of_crossR_eq_zero hqp h0
    refine ⟨q - p, fun x hx => ?_⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | hx_r
    · exact ⟨0, by simp⟩
    · exact ⟨1, by simp [vadd_eq_add]⟩
    · rw [hx_r]
      refine ⟨inner ℝ (r - p) (q - p) / ‖q - p‖ ^ 2, ?_⟩
      rw [vadd_eq_add, ← hpar]; abel

/-- Lagrange's identity in `E3`: `‖crossR a b‖² + ⟪a, b⟫² = ‖a‖² * ‖b‖²`. -/
lemma norm_sq_crossR (a b : E3) :
    ‖crossR a b‖ ^ 2 + inner ℝ a b ^ 2 = ‖a‖ ^ 2 * ‖b‖ ^ 2 := by
  rw [norm_sq_E3, norm_sq_E3, norm_sq_E3, inner_E3]
  simp only [crossR_zero, crossR_one, crossR_two]
  ring

/-- Orthonormal basis decomposition in `E3`: for orthogonal unit vectors `u₁, u₂` with
`u₂ = ‖n‖⁻¹ • crossR n u₁` and `⟪n, u₁⟫ = 0`, any `w` orthogonal to `n` satisfies
`⟪w, u₁⟫² + ⟪w, u₂⟫² = ‖w‖²`. -/
lemma ortho_plane_norm_sq {n u₁ w : E3} (hn : n ≠ 0) (hu₁ : ‖u₁‖ = 1)
    (hnu : inner ℝ n u₁ = 0) (hnw : inner ℝ n w = 0) :
    inner ℝ w u₁ ^ 2 + inner ℝ w (‖n‖⁻¹ • crossR n u₁) ^ 2 = ‖w‖ ^ 2 := by
  have hn_pos : 0 < ‖n‖ := norm_pos_iff.mpr hn
  have hnsq : ‖n‖ ^ 2 ≠ 0 := pow_ne_zero 2 hn_pos.ne'
  rw [real_inner_smul_right, mul_pow, inv_pow]
  have hkey : ‖n‖ ^ 2 * inner ℝ w u₁ ^ 2 + inner ℝ w (crossR n u₁) ^ 2 =
      ‖n‖ ^ 2 * ‖w‖ ^ 2 := by
    have hnu' : n 0 * u₁ 0 + n 1 * u₁ 1 + n 2 * u₁ 2 = 0 := by rwa [inner_E3] at hnu
    have hnw' : n 0 * w 0 + n 1 * w 1 + n 2 * w 2 = 0 := by rwa [inner_E3] at hnw
    have hu1sq : u₁ 0 ^ 2 + u₁ 1 ^ 2 + u₁ 2 ^ 2 = 1 := by
      rw [← norm_sq_E3, hu₁, one_pow]
    rw [norm_sq_E3, norm_sq_E3, inner_E3, inner_E3]
    simp only [crossR_zero, crossR_one, crossR_two]
    have halg :
        (n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2) * (w 0 * u₁ 0 + w 1 * u₁ 1 + w 2 * u₁ 2) ^ 2 +
        (w 0 * (n 1 * u₁ 2 - n 2 * u₁ 1) + w 1 * (n 2 * u₁ 0 - n 0 * u₁ 2) +
          w 2 * (n 0 * u₁ 1 - n 1 * u₁ 0)) ^ 2 -
        (n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2) * (w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2) *
          (u₁ 0 ^ 2 + u₁ 1 ^ 2 + u₁ 2 ^ 2) =
        -(n 0 * w 0 + n 1 * w 1 + n 2 * w 2) ^ 2 * (u₁ 0 ^ 2 + u₁ 1 ^ 2 + u₁ 2 ^ 2) -
        (n 0 * u₁ 0 + n 1 * u₁ 1 + n 2 * u₁ 2) ^ 2 * (w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2) +
        2 * (n 0 * w 0 + n 1 * w 1 + n 2 * w 2) * (n 0 * u₁ 0 + n 1 * u₁ 1 + n 2 * u₁ 2) *
          (w 0 * u₁ 0 + w 1 * u₁ 1 + w 2 * u₁ 2) := by ring
    rw [hu1sq, mul_one, hnw', hnu'] at halg
    linarith
  field_simp [hnsq]
  linarith

/-! ## Section 2: Isometric Planar Placement & Connected Development for Polygonal Facets -/

/-- Map an entire plane `{z ∈ E3 | ⟪n, z⟫ = ⟪n, p⟫}` isometrically into `E2`, sending
`p ↦ P₂` and `q ↦ Q₂` (for `p ≠ q`, `dist P₂ Q₂ = dist p q`, `n ≠ 0`, `⟪n, q - p⟫ = 0`). -/
@[expose] noncomputable def placePlane (P₂ Q₂ : E2) (p q n : E3) (z : E3) : E2 :=
  let L := ‖q - p‖
  let e₁ := L⁻¹ • (Q₂ - P₂)
  let e₂ := rot90E2 e₁
  let u₁ := L⁻¹ • (q - p)
  let u₂ := ‖n‖⁻¹ • crossR n u₁
  P₂ + inner ℝ (z - p) u₁ • e₁ + inner ℝ (z - p) u₂ • e₂

lemma placePlane_p (P₂ Q₂ : E2) (p q n : E3) : placePlane P₂ Q₂ p q n p = P₂ := by
  simp [placePlane]

lemma placePlane_q {P₂ Q₂ : E2} {p q n : E3} (hpq : p ≠ q) :
    placePlane P₂ Q₂ p q n q = Q₂ := by
  unfold placePlane
  dsimp only
  set L := ‖q - p‖
  have hL : 0 < L := norm_pos_iff.mpr (sub_ne_zero.mpr hpq.symm)
  have hLne : L ≠ 0 := hL.ne'
  have h1 : inner ℝ (q - p) (L⁻¹ • (q - p)) = L := by
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq]
    change L⁻¹ * L ^ 2 = L
    field_simp [hLne]
  have h2 : inner ℝ (q - p) (‖n‖⁻¹ • crossR n (L⁻¹ • (q - p))) = 0 := by
    rw [real_inner_smul_right, crossR_smul_right, real_inner_smul_right, real_inner_comm,
      inner_crossR_right, mul_zero, mul_zero]
  rw [h1, h2, zero_smul, add_zero, smul_smul, mul_inv_cancel₀ hLne, one_smul]
  abel

lemma placePlane_isometry {P₂ Q₂ : E2} {p q n : E3} {c : ℝ}
    (hpq : p ≠ q) (hn : n ≠ 0) (hPQ : dist P₂ Q₂ = dist p q)
    (hp : inner ℝ n p = c) (hq : inner ℝ n q = c)
    {a b : E3} (ha : inner ℝ n a = c) (hb : inner ℝ n b = c) :
    dist (placePlane P₂ Q₂ p q n a) (placePlane P₂ Q₂ p q n b) = dist a b := by
  set L := ‖q - p‖
  have hL : 0 < L := norm_pos_iff.mpr (sub_ne_zero.mpr hpq.symm)
  set e₁ := L⁻¹ • (Q₂ - P₂)
  set e₂ := rot90E2 e₁
  set u₁ := L⁻¹ • (q - p)
  set u₂ := ‖n‖⁻¹ • crossR n u₁
  have hQP_norm : ‖Q₂ - P₂‖ = L := by
    rw [← dist_eq_norm, dist_comm, hPQ, dist_comm, dist_eq_norm]
  have he1_norm : ‖e₁‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hL.le), hQP_norm, inv_mul_cancel₀ hL.ne']
  have he2_norm : ‖e₂‖ = 1 := by rw [norm_rot90E2, he1_norm]
  have he12 : inner ℝ e₁ e₂ = 0 := inner_rot90E2 e₁
  have hu1_norm : ‖u₁‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hL.le), inv_mul_cancel₀ hL.ne']
  have hnu1 : inner ℝ n u₁ = 0 := by
    rw [real_inner_smul_right, inner_sub_right, hq, hp, sub_self, mul_zero]
  have hnab : inner ℝ n (a - b) = 0 := by rw [inner_sub_right, ha, hb, sub_self]
  have hsub2 : placePlane P₂ Q₂ p q n a - placePlane P₂ Q₂ p q n b =
      inner ℝ (a - b) u₁ • e₁ + inner ℝ (a - b) u₂ • e₂ := by
    have ha_eq : placePlane P₂ Q₂ p q n a = P₂ + inner ℝ (a - p) u₁ • e₁ + inner ℝ (a - p) u₂ • e₂ := rfl
    have hb_eq : placePlane P₂ Q₂ p q n b = P₂ + inner ℝ (b - p) u₁ • e₁ + inner ℝ (b - p) u₂ • e₂ := rfl
    have hs1 : (a - p) - (b - p) = a - b := by abel
    have hi1 : inner ℝ (a - p) u₁ - inner ℝ (b - p) u₁ = inner ℝ (a - b) u₁ := by rw [← inner_sub_left, hs1]
    have hi2 : inner ℝ (a - p) u₂ - inner ℝ (b - p) u₂ = inner ℝ (a - b) u₂ := by rw [← inner_sub_left, hs1]
    rw [ha_eq, hb_eq, ← hi1, ← hi2, sub_smul, sub_smul]; abel
  have hsq : dist (placePlane P₂ Q₂ p q n a) (placePlane P₂ Q₂ p q n b) ^ 2 = dist a b ^ 2 := by
    set c1 := inner ℝ (a - b) u₁
    set c2 := inner ℝ (a - b) u₂
    have hcross : inner ℝ (c1 • e₁) (c2 • e₂) = 0 := by
      rw [real_inner_smul_left, real_inner_smul_right, he12, mul_zero, mul_zero]
    have hn1 : ‖c1 • e₁‖ = |c1| := by rw [norm_smul, he1_norm, mul_one, Real.norm_eq_abs]
    have hn2 : ‖c2 • e₂‖ = |c2| := by rw [norm_smul, he2_norm, mul_one, Real.norm_eq_abs]
    rw [dist_eq_norm, dist_eq_norm, hsub2, norm_add_sq_real, hcross, hn1, hn2, sq_abs, sq_abs]
    have hpy := ortho_plane_norm_sq hn hu1_norm hnu1 hnab
    linarith
  nlinarith [dist_nonneg (x := placePlane P₂ Q₂ p q n a) (y := placePlane P₂ Q₂ p q n b),
             dist_nonneg (x := a) (y := b)]

/-- **Generic Planar Connected Development Theorem:**
Any dual-connected finite family `F` of planar polygons in `E3` (each having `≥ 2` vertices and
lying in a plane `⟪n, x⟫ = c` with `n ≠ 0`) admits a connected development `φ`. -/
theorem exists_connected_development_of_dual_connected_planar
    (F : Finset (Finset E3))
    (hplanar : ∀ P ∈ F, 2 ≤ P.card ∧ ∃ (n : E3) (c : ℝ), n ≠ 0 ∧ ∀ x ∈ P, inner ℝ n x = c)
    (hconn : IsDualConnected F) :
    ∃ φ, IsDevelopment F φ ∧ IsConnected F φ := by
  classical
  by_cases hF : F.Nonempty
  · have hextend : ∀ (k : ℕ) (G : Finset (Finset E3)),
        G ⊆ F → G.Nonempty → (F \ G).card = k →
        (∃ φ, IsDevelopment G φ ∧ IsConnected G φ) →
        ∃ φ, IsDevelopment F φ ∧ IsConnected F φ := by
      intro k
      induction k with
      | zero =>
        intro G hGF _ hrem hdev
        have hGF_eq : G = F := by
          have hs : F \ G = ∅ := Finset.card_eq_zero.mp hrem
          exact Finset.Subset.antisymm hGF (Finset.sdiff_eq_empty_iff_subset.mp hs)
        rwa [← hGF_eq]
      | succ k ih =>
        intro G hGF hGne hrem ⟨φ, hdevG, hconnG⟩
        obtain ⟨T0, hT0⟩ := hGne
        have hdiff_ne : (F \ G).Nonempty := Finset.card_pos.mp (by omega)
        obtain ⟨T1, hT1⟩ := hdiff_ne
        have hpath := hconn T0 (hGF hT0) T1 (Finset.mem_sdiff.mp hT1).1
        have hstep : ∃ T ∈ G, ∃ T' ∈ F \ G, DualAdj T T' := by
          have hwalk : ∀ {A B : Finset E3},
              Relation.ReflTransGen (fun X Y => X ∈ F ∧ Y ∈ F ∧ DualAdj X Y) A B →
              A ∈ G → B ∈ F \ G → ∃ T ∈ G, ∃ T' ∈ F \ G, DualAdj T T' := by
            intro A B hrel
            induction hrel with
            | refl => intro hA hB; exact absurd hA (Finset.mem_sdiff.mp hB).2
            | @tail X Y _ hlast ih_walk =>
              intro hA hY
              by_cases hX : X ∈ G
              · exact ⟨X, hX, Y, hY, hlast.2.2⟩
              · exact ih_walk hA (Finset.mem_sdiff.mpr ⟨hlast.1, hX⟩)
          exact hwalk hpath hT0 hT1
        obtain ⟨T, hTG, T', hT'diff, p, q, hpq, hpT, hqT, hpT', hqT'⟩ := hstep
        have hT'F : T' ∈ F := (Finset.mem_sdiff.mp hT'diff).1
        have hT'nG : T' ∉ G := (Finset.mem_sdiff.mp hT'diff).2
        obtain ⟨_, n, c, hn_ne, hn_eq⟩ := hplanar T' hT'F
        let φ' : Finset E3 → E3 → E2 :=
          fun A z => if A = T' then placePlane (φ T p) (φ T q) p q n z else φ A z
        have hdevG' : IsDevelopment (insert T' G) φ' := by
          intro A hA a ha b hb
          rcases Finset.mem_insert.mp hA with rfl | hAG
          · simp only [φ', ↓reduceIte]
            exact placePlane_isometry hpq hn_ne (hdevG T hTG p hpT q hqT)
              (hn_eq p hpT') (hn_eq q hqT') (hn_eq a ha) (hn_eq b hb)
          · have hne : A ≠ T' := fun h => hT'nG (h ▸ hAG)
            simp only [φ', hne, ↓reduceIte]
            exact hdevG A hAG a ha b hb
        have hhinged_TT' : Hinged φ' T T' := by
          have hne : T ≠ T' := fun h => hT'nG (h ▸ hTG)
          refine ⟨p, q, hpq, hpT, hqT, hpT', hqT', ?_, ?_⟩
          · simp [φ', hne, placePlane_p]
          · simp [φ', hne, placePlane_q hpq]
        have hhinged_T'T : Hinged φ' T' T := by
          obtain ⟨u, v, huv, hu1, hv1, hu2, hv2, hfu, hfv⟩ := hhinged_TT'
          exact ⟨u, v, huv, hu2, hv2, hu1, hv1, hfu.symm, hfv.symm⟩
        have hconnG' : IsConnected (insert T' G) φ' := by
          have hlift : ∀ {A B},
              Relation.ReflTransGen (fun X Y => X ∈ G ∧ Y ∈ G ∧ Hinged φ X Y) A B →
              Relation.ReflTransGen (fun X Y => X ∈ insert T' G ∧ Y ∈ insert T' G ∧ Hinged φ' X Y)
                A B := by
            intro A B hr
            induction hr with
            | refl => exact Relation.ReflTransGen.refl
            | @tail X Y _ hstep ih_r =>
              obtain ⟨hX, hY, u, v, huv, huX, hvX, huY, hvY, hfu, hfv⟩ := hstep
              have hXne : X ≠ T' := fun h => hT'nG (h ▸ hX)
              have hYne : Y ≠ T' := fun h => hT'nG (h ▸ hY)
              exact Relation.ReflTransGen.tail ih_r
                ⟨Finset.mem_insert_of_mem hX, Finset.mem_insert_of_mem hY,
                 u, v, huv, huX, hvX, huY, hvY,
                 by simpa [φ', hXne, hYne] using hfu,
                 by simpa [φ', hXne, hYne] using hfv⟩
          have hstep_TT' : Relation.ReflTransGen
              (fun X Y => X ∈ insert T' G ∧ Y ∈ insert T' G ∧ Hinged φ' X Y) T T' :=
            Relation.ReflTransGen.single
              ⟨Finset.mem_insert_of_mem hTG, Finset.mem_insert_self .., hhinged_TT'⟩
          have hstep_T'T : Relation.ReflTransGen
              (fun X Y => X ∈ insert T' G ∧ Y ∈ insert T' G ∧ Hinged φ' X Y) T' T :=
            Relation.ReflTransGen.single
              ⟨Finset.mem_insert_self .., Finset.mem_insert_of_mem hTG, hhinged_T'T⟩
          intro A hA B hB
          rcases Finset.mem_insert.mp hA with rfl | hAG <;>
            rcases Finset.mem_insert.mp hB with rfl | hBG
          · exact Relation.ReflTransGen.refl
          · exact hstep_T'T.trans (hlift (hconnG T hTG B hBG))
          · exact (hlift (hconnG A hAG T hTG)).trans hstep_TT'
          · exact hlift (hconnG A hAG B hBG)
        have hrem' : (F \ insert T' G).card = k := by
          have heq : F \ insert T' G = (F \ G).erase T' := by ext X; simp [and_left_comm]
          rw [heq, Finset.card_erase_of_mem hT'diff, hrem]
          omega
        exact ih (insert T' G) (Finset.insert_subset hT'F hGF) ⟨T', Finset.mem_insert_self ..⟩
          hrem' ⟨φ', hdevG', hconnG'⟩
    obtain ⟨T0, hT0F⟩ := hF
    obtain ⟨hcard0, n, c, hn_ne, hn_eq⟩ := hplanar T0 hT0F
    obtain ⟨p, hp0, q, hq0, hpq⟩ := Finset.one_lt_card.mp (by omega : 1 < T0.card)
    let P₂ : E2 := 0
    let Q₂ : E2 := WithLp.toLp 2 (fun i : Fin 2 => match i with | ⟨0, _⟩ => dist p q | ⟨1, _⟩ => 0)
    have hPQ : dist P₂ Q₂ = dist p q := by
      rw [dist_comm, dist_eq_norm]
      have hsq : ‖Q₂ - P₂‖ ^ 2 = dist p q ^ 2 := by simp [P₂, Q₂, norm_sq_E2]
      nlinarith [norm_nonneg (Q₂ - P₂), dist_nonneg (x := p) (y := q)]
    let φ0 : Finset E3 → E3 → E2 := fun _ z => placePlane P₂ Q₂ p q n z
    have hdev0 : IsDevelopment {T0} φ0 := by
      intro A hA a ha b hb
      rw [Finset.mem_singleton.mp hA] at ha hb
      exact placePlane_isometry hpq hn_ne hPQ (hn_eq p hp0) (hn_eq q hq0) (hn_eq a ha) (hn_eq b hb)
    have hconn0 : IsConnected {T0} φ0 := by
      intro A hA B hB; rw [Finset.mem_singleton.mp hA, Finset.mem_singleton.mp hB]
    exact hextend (F \ {T0}).card {T0} (Finset.singleton_subset_iff.mpr hT0F)
      ⟨T0, Finset.mem_singleton_self _⟩ rfl ⟨φ0, hdev0, hconn0⟩
  · rw [Finset.not_nonempty_iff_eq_empty] at hF
    subst hF
    exact ⟨fun _ _ => 0, fun _ h => by simp at h, fun _ h => by simp at h⟩

/-! ## Section 3: Polygonal Mesh Combinatorics & Convexity Theorems -/

/-- Fan triangulation helper from apex `v0` across `rest = [v1, v2, ..., v_{k-1}]`. -/
@[expose] def polyFanTrisGo (v0 : ℕ) : List ℕ → List (ℕ × ℕ × ℕ)
  | a :: b :: rest => (v0, a, b) :: polyFanTrisGo v0 (b :: rest)
  | _ => []

/-- Fan triangulation of a cyclic polygon `[v0, v1, ..., v_{k-1}]` into `k - 2` triangles. -/
@[expose] def polyFanTris : List ℕ → List (ℕ × ℕ × ℕ)
  | v0 :: rest => polyFanTrisGo v0 rest
  | [] => []

lemma mem_polyFanTrisGo_iff (v0 : ℕ) :
    ∀ (l : List ℕ) (t : ℕ × ℕ × ℕ),
      t ∈ polyFanTrisGo v0 l ↔
        ∃ j : ℕ, ∃ hj : j + 1 < l.length, t = (v0, l[j]'(by omega), l[j + 1]'hj)
  | [], t => by simp [polyFanTrisGo]
  | [_], t => by simp [polyFanTrisGo]
  | a :: b :: rest, t => by
    simp only [polyFanTrisGo, List.mem_cons]
    rw [mem_polyFanTrisGo_iff v0 (b :: rest) t]
    constructor
    · rintro (rfl | ⟨j, hj, rfl⟩)
      · exact ⟨0, by simp, rfl⟩
      · exact ⟨j + 1, by simp only [List.length_cons] at hj ⊢; omega, rfl⟩
    · rintro ⟨j, hj, rfl⟩
      cases j with
      | zero => left; rfl
      | succ j' =>
        right
        exact ⟨j', by simp only [List.length_cons] at hj ⊢; omega, rfl⟩

lemma mem_polyFanTris_iff (P : List ℕ) (t : ℕ × ℕ × ℕ) :
    t ∈ polyFanTris P ↔
      ∃ j : ℕ, 1 ≤ j ∧ ∃ hj : j + 1 < P.length,
        t = (P[0]'(by omega), P[j]'(by omega), P[j + 1]'hj) := by
  cases P with
  | nil => simp [polyFanTris]
  | cons v0 rest =>
    simp only [polyFanTris]
    rw [mem_polyFanTrisGo_iff v0 rest t]
    constructor
    · rintro ⟨j, hj, rfl⟩
      exact ⟨j + 1, by omega, by simp only [List.length_cons] at hj ⊢; omega, rfl⟩
    · rintro ⟨j, hj1, hj, rfl⟩
      cases j with
      | zero => omega
      | succ j' =>
        exact ⟨j', by simp only [List.length_cons] at hj ⊢; omega, rfl⟩

lemma polyFanTris_mem_poly {P : List ℕ} {t : ℕ × ℕ × ℕ} (ht : t ∈ polyFanTris P) :
    t.1 ∈ P ∧ t.2.1 ∈ P ∧ t.2.2 ∈ P := by
  rw [mem_polyFanTris_iff] at ht
  obtain ⟨j, _, hj, rfl⟩ := ht
  exact ⟨List.getElem_mem _, List.getElem_mem _, List.getElem_mem _⟩

open Classical in
/-- The `Finset E3` of vertices of a polygon `P : List ℕ` in `M : IntMesh`. -/
@[expose] noncomputable def IntMesh.polyFinset (M : IntMesh) (P : List ℕ) : Finset E3 :=
  (P.map M.pt).toFinset

open Classical in
/-- The family of polygonal facets of `polys` as a `Finset (Finset E3)`. -/
@[expose] noncomputable def IntMesh.polyFinsets (M : IntMesh) (polys : List (List ℕ)) :
    Finset (Finset E3) :=
  (polys.map M.polyFinset).toFinset

/-- Outward area-weighted normal of a polygon `P = [v0, v1, v2, ...]` from its first 3 vertices. -/
@[expose] noncomputable def IntMesh.polyNormal (M : IntMesh) (P : List ℕ) : E3 :=
  crossR (M.pt (P.getD 1 0) - M.pt (P.getD 0 0)) (M.pt (P.getD 2 0) - M.pt (P.getD 0 0))

/-- Plane offset `⟪n_P, pt v0⟫` of polygon `P`. -/
@[expose] noncomputable def IntMesh.polyOffset (M : IntMesh) (P : List ℕ) : ℝ :=
  inner ℝ (M.polyNormal P) (M.pt (P.getD 0 0))

/-- Closed half-space intersection of a list of polygons. -/
@[expose] def IntMesh.polyHalfspaceInter (M : IntMesh) (polys : List (List ℕ)) : Set E3 :=
  {x : E3 | ∀ P ∈ polys, inner ℝ (M.polyNormal P) x ≤ M.polyOffset P}

lemma IntMesh.mem_polyFinset_iff (M : IntMesh) (hnd : M.verts.Nodup)
    {P : List ℕ} (hP : ∀ v ∈ P, v < M.verts.length) {u : ℕ} (hu : u < M.verts.length) :
    M.pt u ∈ M.polyFinset P ↔ u ∈ P := by
  unfold IntMesh.polyFinset
  rw [List.mem_toFinset, List.mem_map]
  constructor
  · rintro ⟨v, hv, heq⟩
    have := M.pt_inj_of_nodup hnd (hP v hv) hu heq
    rwa [← this]
  · intro huP; exact ⟨u, huP, rfl⟩

/-- Discrete intermediate value theorem on a sequence `f 1, ..., f m` with `0 ≤ f 1` and `f m ≤ 0`. -/
private lemma exists_sign_change (f : ℕ → ℝ) :
    ∀ m : ℕ, 1 ≤ m → 0 ≤ f 1 → f m ≤ 0 →
      (m = 1 ∨ ∃ j : ℕ, 1 ≤ j ∧ j + 1 ≤ m ∧ 0 ≤ f j ∧ f (j + 1) ≤ 0) := by
  intro m
  induction m with
  | zero => intro h1; omega
  | succ m ih =>
    intro h1 hf1 hfm
    by_cases hm0 : m = 0
    · left; omega
    · have hm1 : 1 ≤ m := by omega
      by_cases hf : 0 ≤ f m
      · right; exact ⟨m, hm1, le_rfl, hf, hfm⟩
      · have hle : f m ≤ 0 := le_of_not_ge hf
        rcases ih hm1 hf1 hle with rfl | ⟨j, hj1, hjm, hfj, hfj1⟩
        · right; exact ⟨1, le_rfl, by omega, hf1, hfm⟩
        · right; exact ⟨j, hj1, by omega, hfj, hfj1⟩

/-- Every polygon `P ∈ polys` satisfying the coplanarity / strict half-space hypotheses is an
`IsFacet M.vertSet (M.polyFinset P)`. -/
lemma IntMesh.isFacet_of_poly (M : IntMesh) (hnd : M.verts.Nodup)
    {P : List ℕ} (hPlen : 3 ≤ P.length) (hPnd : P.Nodup)
    (hPbd : ∀ v ∈ P, v < M.verts.length)
    (hcopl : ∀ v ∈ P, inner ℝ (M.polyNormal P) (M.pt v) = M.polyOffset P)
    (hstrict : ∀ v < M.verts.length, v ∉ P → inner ℝ (M.polyNormal P) (M.pt v) < M.polyOffset P)
    (hq0 : inner ℝ (M.polyNormal P) M.q0E3 < M.polyOffset P) :
    IsFacet M.vertSet (M.polyFinset P) := by
  have hne_n : M.polyNormal P ≠ 0 := by
    intro h0; unfold IntMesh.polyOffset at hq0
    rw [h0, inner_zero_left, inner_zero_left] at hq0; exact lt_irrefl 0 hq0
  have hsub : M.polyFinset P ⊆ M.vertSet := by
    intro x hx
    unfold IntMesh.polyFinset at hx
    rw [List.mem_toFinset, List.mem_map] at hx
    obtain ⟨v, hv, rfl⟩ := hx
    exact M.pt_mem_vertSet (hPbd v hv)
  have hcard : 3 ≤ (M.polyFinset P).card := by
    have hmap_nd : (P.map M.pt).Nodup := by
      rw [List.nodup_iff_injective_getElem]
      intro ⟨i, hi⟩ ⟨j, hj⟩ heq
      simp only [List.length_map] at hi hj
      simp only [List.getElem_map] at heq
      have hinj := M.pt_inj_of_nodup hnd (hPbd _ (List.getElem_mem hi)) (hPbd _ (List.getElem_mem hj)) heq
      have hinjF : Function.Injective (fun k : Fin P.length => P[k.val]) :=
        List.nodup_iff_injective_getElem.mp hPnd
      exact Fin.ext (by simpa using congrArg Fin.val (@hinjF ⟨i, hi⟩ ⟨j, hj⟩ hinj))
    unfold IntMesh.polyFinset
    rw [List.toFinset_card_of_nodup hmap_nd, List.length_map]
    exact hPlen
  have h0lt : 0 < P.length := by omega
  have h1lt : 1 < P.length := by omega
  have h2lt : 2 < P.length := by omega
  have h0m : P.getD 0 0 ∈ P := by rw [list_getD_eq_getElem _ _ h0lt]; exact List.getElem_mem h0lt
  have h1m : P.getD 1 0 ∈ P := by rw [list_getD_eq_getElem _ _ h1lt]; exact List.getElem_mem h1lt
  have h2m : P.getD 2 0 ∈ P := by rw [list_getD_eq_getElem _ _ h2lt]; exact List.getElem_mem h2lt
  refine ⟨hsub, hcard,
    ⟨M.pt (P.getD 0 0), List.mem_toFinset.mpr (List.mem_map_of_mem h0m),
     M.pt (P.getD 1 0), List.mem_toFinset.mpr (List.mem_map_of_mem h1m),
     M.pt (P.getD 2 0), List.mem_toFinset.mpr (List.mem_map_of_mem h2m),
     not_collinear_of_crossR_ne hne_n⟩,
    M.polyNormal P, M.polyOffset P, hne_n, ?_, ?_⟩
  · intro x hx
    unfold IntMesh.polyFinset at hx
    rw [List.mem_toFinset, List.mem_map] at hx
    obtain ⟨v, hv, rfl⟩ := hx
    exact hcopl v hv
  · intro x hx hxnot
    unfold IntMesh.vertSet at hx
    rw [List.mem_toFinset, List.mem_map] at hx
    obtain ⟨pv, hpv, rfl⟩ := hx
    obtain ⟨v, hv_lt, hv_eq⟩ := List.mem_iff_getElem.mp hpv
    have hpt : M.pt v = M.toE3 pv := by
      unfold IntMesh.pt IntMesh.ptZ; rw [list_getD_eq_getElem _ _ hv_lt, hv_eq]
    rw [← hpt] at hxnot ⊢
    have hv_not : v ∉ P := fun h => hxnot ((M.mem_polyFinset_iff hnd hPbd hv_lt).mpr h)
    exact hstrict v hv_lt hv_not

private lemma crossR_sub_sub_shift (A B y : E3) :
    crossR (A - y) (B - y) = crossR (B - A) (y - A) := by
  rw [E3_ext_iff]; refine ⟨?_, ?_, ?_⟩ <;>
    simp only [PiLp.sub_apply, crossR_zero, crossR_one, crossR_two] <;> ring

private lemma crossR_sub_neg_shift (A B y : E3) :
    crossR (B - y) (A - y) = -crossR (B - A) (y - A) := by
  rw [crossR_anticomm, crossR_sub_sub_shift]

private lemma crossR_sub_flip (A B y : E3) :
    crossR (B - A) (y - A) = -crossR (A - B) (y - B) := by
  rw [← crossR_sub_sub_shift, ← crossR_sub_sub_shift, crossR_anticomm]

private lemma lc_nonneg_of_plane_ineq {la lb lc cy cu cw : ℝ}
    (hsum : la + lb + lc = 1) (hy : cy ≤ cu) (hw : cw < cu)
    (heq : cy = la * cu + lb * cu + lc * cw) : 0 ≤ lc := by
  by_contra hlt; push Not at hlt
  have h1 : la * cu + lb * cu = (1 - lc) * cu := by
    have : la + lb = 1 - lc := by linarith
    rw [← add_mul, this]
  have h2 : lc * cu < lc * cw := mul_lt_mul_of_neg_left hw hlt
  linarith

private lemma bary3_of_plane (A B C y : E3)
    (hne : crossR (B - A) (C - A) ≠ 0)
    (hplane : inner ℝ (crossR (B - A) (C - A)) (y - A) = 0) :
    inner ℝ (crossR (B - A) (C - A)) (crossR (B - y) (C - y)) / ‖crossR (B - A) (C - A)‖ ^ 2 +
    inner ℝ (crossR (B - A) (C - A)) (crossR (C - y) (A - y)) / ‖crossR (B - A) (C - A)‖ ^ 2 +
    inner ℝ (crossR (B - A) (C - A)) (crossR (A - y) (B - y)) / ‖crossR (B - A) (C - A)‖ ^ 2 = 1 ∧
    (inner ℝ (crossR (B - A) (C - A)) (crossR (B - y) (C - y)) / ‖crossR (B - A) (C - A)‖ ^ 2) • A +
    (inner ℝ (crossR (B - A) (C - A)) (crossR (C - y) (A - y)) / ‖crossR (B - A) (C - A)‖ ^ 2) • B +
    (inner ℝ (crossR (B - A) (C - A)) (crossR (A - y) (B - y)) / ‖crossR (B - A) (C - A)‖ ^ 2) • C = y := by
  set nt := crossR (B - A) (C - A)
  have hnt2 : 0 < ‖nt‖ ^ 2 := by positivity
  refine ⟨?_, ?_⟩
  · have hcs := crossR_barycentric_sum A B C y
    have h1 : inner ℝ nt (crossR (B - y) (C - y)) + inner ℝ nt (crossR (C - y) (A - y)) +
        inner ℝ nt (crossR (A - y) (B - y)) = ‖nt‖ ^ 2 := by
      rw [← inner_add_right, ← inner_add_right, hcs, real_inner_self_eq_norm_sq]
    rw [← add_div, ← add_div, h1, div_self hnt2.ne']
  · have hbc := crossR_barycentric_comb A B C y
    change inner ℝ nt (crossR (B - y) (C - y)) • A +
        inner ℝ nt (crossR (C - y) (A - y)) • B +
        inner ℝ nt (crossR (A - y) (B - y)) • C +
        inner ℝ nt (y - A) • nt = ‖nt‖ ^ 2 • y at hbc
    rw [hplane, zero_smul, add_zero] at hbc
    have h2 : (‖nt‖ ^ 2)⁻¹ • (‖nt‖ ^ 2 • y) = y := by
      rw [smul_smul, inv_mul_cancel₀ hnt2.ne', one_smul]
    calc (inner ℝ nt (crossR (B - y) (C - y)) / ‖nt‖ ^ 2) • A +
          (inner ℝ nt (crossR (C - y) (A - y)) / ‖nt‖ ^ 2) • B +
          (inner ℝ nt (crossR (A - y) (B - y)) / ‖nt‖ ^ 2) • C
        = (‖nt‖ ^ 2)⁻¹ • (inner ℝ nt (crossR (B - y) (C - y)) • A +
            inner ℝ nt (crossR (C - y) (A - y)) • B +
            inner ℝ nt (crossR (A - y) (B - y)) • C) := by
          simp only [div_eq_inv_mul, smul_add, smul_smul]
      _ = (‖nt‖ ^ 2)⁻¹ • (‖nt‖ ^ 2 • y) := congrArg ((‖nt‖ ^ 2)⁻¹ • ·) hbc
      _ = y := h2

private lemma edge_halfplane_nonneg_E3 {nP nQ u v w y : E3} {cP cQ lam : ℝ}
    (hnP : nP ≠ 0) (hlam : 0 < lam) (hcr : crossR (v - u) (w - u) = lam • nP)
    (hnu : inner ℝ nP u = cP) (hny : inner ℝ nP y = cP)
    (hQu : inner ℝ nQ u = cQ) (hQv : inner ℝ nQ v = cQ)
    (hQy : inner ℝ nQ y ≤ cQ) (hQw : inner ℝ nQ w < cQ) :
    0 ≤ inner ℝ nP (crossR (v - u) (y - u)) := by
  have hnt_ne : crossR (v - u) (w - u) ≠ 0 := by rw [hcr]; exact smul_ne_zero hlam.ne' hnP
  have hyu : inner ℝ (crossR (v - u) (w - u)) (y - u) = 0 := by
    rw [hcr, real_inner_smul_left, inner_sub_right, hny, hnu, sub_self, mul_zero]
  obtain ⟨hsum1, hcomb⟩ := bary3_of_plane u v w y hnt_ne hyu
  set nt := crossR (v - u) (w - u)
  have hinnerQ : inner ℝ nQ y =
      (inner ℝ nt (crossR (v - y) (w - y)) / ‖nt‖ ^ 2) * cQ +
      (inner ℝ nt (crossR (w - y) (u - y)) / ‖nt‖ ^ 2) * cQ +
      (inner ℝ nt (crossR (u - y) (v - y)) / ‖nt‖ ^ 2) * inner ℝ nQ w := by
    calc inner ℝ nQ y
        = inner ℝ nQ
            ((inner ℝ nt (crossR (v - y) (w - y)) / ‖nt‖ ^ 2) • u +
             (inner ℝ nt (crossR (w - y) (u - y)) / ‖nt‖ ^ 2) • v +
             (inner ℝ nt (crossR (u - y) (v - y)) / ‖nt‖ ^ 2) • w) :=
            congrArg (inner ℝ nQ) hcomb.symm
      _ = _ := by
            rw [inner_add_right, inner_add_right, real_inner_smul_right,
              real_inner_smul_right, real_inner_smul_right, hQu, hQv]
  have hlc_nn := lc_nonneg_of_plane_ineq hsum1 hQy hQw hinnerQ
  have hnt2 : 0 < ‖nt‖ ^ 2 := by positivity
  have hmul : 0 ≤ inner ℝ nt (crossR (u - y) (v - y)) := by
    have h := mul_nonneg hlc_nn hnt2.le
    rwa [div_mul_cancel₀ _ hnt2.ne'] at h
  rw [crossR_sub_sub_shift u v y, show nt = lam • nP from hcr, real_inner_smul_left] at hmul
  exact nonneg_of_mul_nonneg_right hmul hlam

private lemma mem_convexHull_tri_of_plane_E3 {nP a b c y : E3} {cP lam : ℝ}
    (hnP : nP ≠ 0) (hlam : 0 < lam) (hcr : crossR (b - a) (c - a) = lam • nP)
    (hna : inner ℝ nP a = cP) (hny : inner ℝ nP y = cP)
    (hab : 0 ≤ inner ℝ nP (crossR (b - a) (y - a)))
    (hbc : 0 ≤ inner ℝ nP (crossR (c - b) (y - b)))
    (hac : inner ℝ nP (crossR (c - a) (y - a)) ≤ 0) :
    y ∈ convexHull ℝ ({a, b, c} : Set E3) := by
  have hnt_ne : crossR (b - a) (c - a) ≠ 0 := by rw [hcr]; exact smul_ne_zero hlam.ne' hnP
  have hya : inner ℝ (crossR (b - a) (c - a)) (y - a) = 0 := by
    rw [hcr, real_inner_smul_left, inner_sub_right, hny, hna, sub_self, mul_zero]
  obtain ⟨hsum1, hcomb⟩ := bary3_of_plane a b c y hnt_ne hya
  have hnt2 : 0 < ‖crossR (b - a) (c - a)‖ ^ 2 := by positivity
  have hla : 0 ≤ inner ℝ (crossR (b - a) (c - a)) (crossR (b - y) (c - y)) / ‖crossR (b - a) (c - a)‖ ^ 2 := by
    apply div_nonneg _ hnt2.le
    rw [hcr, real_inner_smul_left, crossR_sub_sub_shift b c y]
    exact mul_nonneg hlam.le hbc
  have hlb : 0 ≤ inner ℝ (crossR (b - a) (c - a)) (crossR (c - y) (a - y)) / ‖crossR (b - a) (c - a)‖ ^ 2 := by
    apply div_nonneg _ hnt2.le
    rw [hcr, real_inner_smul_left, crossR_sub_neg_shift a c y, inner_neg_right]
    exact mul_nonneg hlam.le (by linarith)
  have hlc : 0 ≤ inner ℝ (crossR (b - a) (c - a)) (crossR (a - y) (b - y)) / ‖crossR (b - a) (c - a)‖ ^ 2 := by
    apply div_nonneg _ hnt2.le
    rw [hcr, real_inner_smul_left, crossR_sub_sub_shift a b y]
    exact mul_nonneg hlam.le hab
  exact mem_convexHull_triple hla hlb hlc hsum1 hcomb

/-- Key polygonal face-inclusion lemma: if `y ∈ polyHalfspaceInter polys` lies on the supporting
plane of polygon `P ∈ polys`, then `y ∈ convexHull ℝ (M.polyFinset P)`. -/
lemma IntMesh.mem_convexHull_poly_of_mem_K_of_eq (M : IntMesh)
    (polys : List (List ℕ))
    (hpoly_valid : ∀ P ∈ polys, 3 ≤ P.length ∧ P.Nodup ∧ ∀ v ∈ P, v < M.verts.length)
    (hcopl : ∀ P ∈ polys, ∀ v ∈ P, inner ℝ (M.polyNormal P) (M.pt v) = M.polyOffset P)
    (hstrict : ∀ P ∈ polys, ∀ v < M.verts.length, v ∉ P →
      inner ℝ (M.polyNormal P) (M.pt v) < M.polyOffset P)
    (hq0 : ∀ P ∈ polys, inner ℝ (M.polyNormal P) M.q0E3 < M.polyOffset P)
    (hfan_pos : ∀ P ∈ polys, ∀ t ∈ polyFanTris P, 0 < inner ℝ (M.polyNormal P) (M.realNormal t))
    (hcorner_pos : ∀ P ∈ polys, ∀ i < P.length,
      0 < inner ℝ (M.polyNormal P)
        (crossR (M.pt (P.getD ((i + 1) % P.length) 0) - M.pt (P.getD i 0))
                (M.pt (P.getD ((i + 2) % P.length) 0) - M.pt (P.getD i 0))))
    (hopp : ∀ P ∈ polys, ∀ i < P.length,
      ∃ Q ∈ polys, P.getD i 0 ∈ Q ∧ P.getD ((i + 1) % P.length) 0 ∈ Q ∧
        P.getD ((i + 2) % P.length) 0 ∉ Q)
    {P : List ℕ} (hP : P ∈ polys)
    {y : E3} (hyK : y ∈ M.polyHalfspaceInter polys)
    (hyeq : inner ℝ (M.polyNormal P) y = M.polyOffset P) :
    y ∈ convexHull ℝ (M.polyFinset P : Set E3) := by
  obtain ⟨hPlen, _, hPbd⟩ := hpoly_valid P hP
  have hnP_ne : M.polyNormal P ≠ 0 := by
    intro h0; have hq := hq0 P hP; unfold IntMesh.polyOffset at hq
    rw [h0, inner_zero_left, inner_zero_left] at hq; exact lt_irrefl 0 hq
  have hnorm_par : ∀ a b c : ℕ, a ∈ P → b ∈ P → c ∈ P →
      0 < inner ℝ (M.polyNormal P) (crossR (M.pt b - M.pt a) (M.pt c - M.pt a)) →
      ∃ lam : ℝ, 0 < lam ∧ crossR (M.pt b - M.pt a) (M.pt c - M.pt a) = lam • M.polyNormal P := by
    intro a b c ha hb hc hpos
    have hperp_b : inner ℝ (M.pt b - M.pt a) (M.polyNormal P) = 0 := by
      rw [real_inner_comm, inner_sub_right, hcopl P hP b hb, hcopl P hP a ha, sub_self]
    have hperp_c : inner ℝ (M.pt c - M.pt a) (M.polyNormal P) = 0 := by
      rw [real_inner_comm, inner_sub_right, hcopl P hP c hc, hcopl P hP a ha, sub_self]
    have hcr0 : crossR (M.polyNormal P) (crossR (M.pt b - M.pt a) (M.pt c - M.pt a)) = 0 := by
      rw [crossR_anticomm, crossR_crossR, hperp_b, hperp_c, zero_smul, zero_smul, sub_zero, neg_zero]
    refine ⟨inner ℝ (crossR (M.pt b - M.pt a) (M.pt c - M.pt a)) (M.polyNormal P) / ‖M.polyNormal P‖ ^ 2, ?_,
      eq_smul_of_crossR_eq_zero hnP_ne hcr0⟩
    rw [real_inner_comm]
    exact div_pos hpos (pow_pos (norm_pos_iff.mpr hnP_ne) 2)
  have hedge_nonneg : ∀ i < P.length,
      0 ≤ inner ℝ (M.polyNormal P)
        (crossR (M.pt (P.getD ((i + 1) % P.length) 0) - M.pt (P.getD i 0))
                (y - M.pt (P.getD i 0))) := by
    intro i hi
    have huP : P.getD i 0 ∈ P := by rw [list_getD_eq_getElem _ _ hi]; exact List.getElem_mem hi
    have hvP : P.getD ((i + 1) % P.length) 0 ∈ P := by
      have hlt : (i + 1) % P.length < P.length := Nat.mod_lt _ (by omega)
      rw [list_getD_eq_getElem _ _ hlt]; exact List.getElem_mem hlt
    have hwP : P.getD ((i + 2) % P.length) 0 ∈ P := by
      have hlt : (i + 2) % P.length < P.length := Nat.mod_lt _ (by omega)
      rw [list_getD_eq_getElem _ _ hlt]; exact List.getElem_mem hlt
    obtain ⟨Q, hQ, huQ, hvQ, hwNotQ⟩ := hopp P hP i hi
    obtain ⟨lam, hlam_pos, hcr_eq⟩ := hnorm_par (P.getD i 0) (P.getD ((i + 1) % P.length) 0)
      (P.getD ((i + 2) % P.length) 0) huP hvP hwP (hcorner_pos P hP i hi)
    exact edge_halfplane_nonneg_E3 hnP_ne hlam_pos hcr_eq (hcopl P hP _ huP) hyeq
      (hcopl Q hQ _ huQ) (hcopl Q hQ _ hvQ) (hyK Q hQ) (hstrict Q hQ _ (hPbd _ hwP) hwNotQ)
  let f : ℕ → ℝ := fun j =>
    inner ℝ (M.polyNormal P) (crossR (M.pt (P.getD j 0) - M.pt (P.getD 0 0)) (y - M.pt (P.getD 0 0)))
  have hf1 : 0 ≤ f 1 := by
    have h := hedge_nonneg 0 (by omega)
    have hmod : (0 + 1) % P.length = 1 := Nat.mod_eq_of_lt (by omega)
    simpa [f, hmod] using h
  have hflast : f (P.length - 1) ≤ 0 := by
    have h := hedge_nonneg (P.length - 1) (by omega)
    have hmod : (P.length - 1 + 1) % P.length = 0 := by
      rw [Nat.sub_add_cancel (by omega), Nat.mod_self]
    rw [hmod] at h
    dsimp only [f]
    rw [crossR_sub_flip (M.pt (P.getD 0 0)) (M.pt (P.getD (P.length - 1) 0)) y, inner_neg_right]
    linarith
  have hsc := exists_sign_change f (P.length - 1) (by omega) hf1 hflast
  have hj_ex : ∃ j : ℕ, 1 ≤ j ∧ j + 1 < P.length ∧ 0 ≤ f j ∧ f (j + 1) ≤ 0 := by
    rcases hsc with h1 | ⟨j, hj1, hjm, hfj, hfj1⟩
    · omega
    · exact ⟨j, hj1, by omega, hfj, hfj1⟩
  obtain ⟨j, hj1, hjlt, hfj, hfj1⟩ := hj_ex
  have hv0P : P.getD 0 0 ∈ P := by rw [list_getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _
  have hvjP : P.getD j 0 ∈ P := by rw [list_getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _
  have hvj1P : P.getD (j + 1) 0 ∈ P := by rw [list_getD_eq_getElem _ _ hjlt]; exact List.getElem_mem _
  have ht_mem : (P.getD 0 0, P.getD j 0, P.getD (j + 1) 0) ∈ polyFanTris P := by
    rw [mem_polyFanTris_iff]
    refine ⟨j, hj1, hjlt, ?_⟩
    rw [list_getD_eq_getElem _ _ (by omega), list_getD_eq_getElem _ _ (by omega),
      list_getD_eq_getElem _ _ hjlt]
  have hfan_t : 0 < inner ℝ (M.polyNormal P)
      (crossR (M.pt (P.getD j 0) - M.pt (P.getD 0 0)) (M.pt (P.getD (j + 1) 0) - M.pt (P.getD 0 0))) := by
    have h := hfan_pos P hP (P.getD 0 0, P.getD j 0, P.getD (j + 1) 0) ht_mem
    unfold IntMesh.realNormal at h; exact h
  obtain ⟨lam, hlam_pos, hcr_eq⟩ := hnorm_par (P.getD 0 0) (P.getD j 0) (P.getD (j + 1) 0) hv0P hvjP hvj1P hfan_t
  have hedge_j : 0 ≤ inner ℝ (M.polyNormal P)
      (crossR (M.pt (P.getD (j + 1) 0) - M.pt (P.getD j 0)) (y - M.pt (P.getD j 0))) := by
    have h := hedge_nonneg j (by omega)
    rwa [Nat.mod_eq_of_lt hjlt] at h
  have hy_tri := mem_convexHull_tri_of_plane_E3 hnP_ne hlam_pos hcr_eq (hcopl P hP _ hv0P) hyeq
    hfj hedge_j hfj1
  refine convexHull_mono ?_ hy_tri
  intro z hz
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
  rw [Finset.mem_coe]
  unfold IntMesh.polyFinset
  rcases hz with rfl | rfl | rfl
  · exact List.mem_toFinset.mpr (List.mem_map_of_mem hv0P)
  · exact List.mem_toFinset.mpr (List.mem_map_of_mem hvjP)
  · exact List.mem_toFinset.mpr (List.mem_map_of_mem hvj1P)

/-- Helper: every triangle normal `M.realNormal t` of a fan triangle `t ∈ polyFanTris P` is a
positive scalar multiple of `M.polyNormal P`, and `M.realOffset t = lam * M.polyOffset P`. -/
private lemma fan_realNormal_eq_smul_polyNormal (M : IntMesh)
    {P : List ℕ}
    (hcopl : ∀ v ∈ P, inner ℝ (M.polyNormal P) (M.pt v) = M.polyOffset P)
    (hq0 : inner ℝ (M.polyNormal P) M.q0E3 < M.polyOffset P)
    {t : ℕ × ℕ × ℕ} (ht : t ∈ polyFanTris P)
    (hpos : 0 < inner ℝ (M.polyNormal P) (M.realNormal t)) :
    ∃ lam : ℝ, 0 < lam ∧ M.realNormal t = lam • M.polyNormal P ∧ M.realOffset t = lam * M.polyOffset P := by
  have hnP_ne : M.polyNormal P ≠ 0 := by
    intro h0; unfold IntMesh.polyOffset at hq0
    rw [h0, inner_zero_left, inner_zero_left] at hq0; exact lt_irrefl 0 hq0
  obtain ⟨h1, h2, h3⟩ := polyFanTris_mem_poly ht
  have hp1 : inner ℝ (M.pt t.2.1 - M.pt t.1) (M.polyNormal P) = 0 := by
    rw [real_inner_comm, inner_sub_right, hcopl t.2.1 h2, hcopl t.1 h1, sub_self]
  have hp2 : inner ℝ (M.pt t.2.2 - M.pt t.1) (M.polyNormal P) = 0 := by
    rw [real_inner_comm, inner_sub_right, hcopl t.2.2 h3, hcopl t.1 h1, sub_self]
  have hcr0 : crossR (M.polyNormal P) (M.realNormal t) = 0 := by
    unfold IntMesh.realNormal
    rw [crossR_anticomm, crossR_crossR, hp1, hp2, zero_smul, zero_smul, sub_zero, neg_zero]
  have heq := eq_smul_of_crossR_eq_zero hnP_ne hcr0
  set lam := inner ℝ (M.realNormal t) (M.polyNormal P) / ‖M.polyNormal P‖ ^ 2
  have hlam : 0 < lam := by
    dsimp only [lam]; rw [real_inner_comm]; exact div_pos hpos (pow_pos (norm_pos_iff.mpr hnP_ne) 2)
  refine ⟨lam, hlam, heq, ?_⟩
  unfold IntMesh.realOffset
  rw [heq, real_inner_smul_left, hcopl t.1 h1]

/-- **Main Polygonal Polytope Theorem:**
Certifies `IsConvexPolytope M.vertSet`, exact `facets M.vertSet = M.polyFinsets polys`, and exact
`(facets M.vertSet).card = polys.length` for any polygonal mesh `polys` whose fan triangulation
forms `M.tris`! -/
theorem IntMesh.isConvexPolytope_and_facets_of_poly (M : IntMesh)
    (polys : List (List ℕ))
    (hnd : M.verts.Nodup)
    (hM_tris : M.tris = polys.flatMap polyFanTris)
    (hM_mani : M.checkClosedManifold = true)
    (hM_span : M.checkNormalsSpan3 = true)
    (hpoly_valid : ∀ P ∈ polys, 3 ≤ P.length ∧ P.Nodup ∧ ∀ v ∈ P, v < M.verts.length)
    (hpoly_dist : ∀ i j : Fin polys.length, i ≠ j →
      ∃ v ∈ polys[i], v ∉ polys[j])
    (hsep : ∀ u < M.verts.length, ∀ v < M.verts.length, u ≠ v →
      ∃ P ∈ polys, v ∈ P ∧ u ∉ P)
    (hcopl : ∀ P ∈ polys, ∀ v ∈ P, inner ℝ (M.polyNormal P) (M.pt v) = M.polyOffset P)
    (hstrict : ∀ P ∈ polys, ∀ v < M.verts.length, v ∉ P →
      inner ℝ (M.polyNormal P) (M.pt v) < M.polyOffset P)
    (hq0 : ∀ P ∈ polys, inner ℝ (M.polyNormal P) M.q0E3 < M.polyOffset P)
    (hfan_pos : ∀ P ∈ polys, ∀ t ∈ polyFanTris P, 0 < inner ℝ (M.polyNormal P) (M.realNormal t))
    (hcorner_pos : ∀ P ∈ polys, ∀ i < P.length,
      0 < inner ℝ (M.polyNormal P)
        (crossR (M.pt (P.getD ((i + 1) % P.length) 0) - M.pt (P.getD i 0))
                (M.pt (P.getD ((i + 2) % P.length) 0) - M.pt (P.getD i 0))))
    (hopp : ∀ P ∈ polys, ∀ i < P.length,
      ∃ Q ∈ polys, P.getD i 0 ∈ Q ∧ P.getD ((i + 1) % P.length) 0 ∈ Q ∧
        P.getD ((i + 2) % P.length) 0 ∉ Q) :
    IsConvexPolytope M.vertSet ∧
    facets M.vertSet = M.polyFinsets polys ∧
    (facets M.vertSet).card = polys.length := by
  classical
  -- Step 1: Every `P ∈ polys` has `inner (polyNormal P) p ≤ polyOffset P` for all `p ∈ M.vertSet`.
  have hpoly_le : ∀ P ∈ polys, ∀ p ∈ M.vertSet, inner ℝ (M.polyNormal P) p ≤ M.polyOffset P := by
    intro P hP p hp
    unfold IntMesh.vertSet at hp
    rw [List.mem_toFinset, List.mem_map] at hp
    obtain ⟨pv, hpv, rfl⟩ := hp
    obtain ⟨v, hv_lt, hv_eq⟩ := List.mem_iff_getElem.mp hpv
    have hpt : M.pt v = M.toE3 pv := by
      unfold IntMesh.pt IntMesh.ptZ; rw [list_getD_eq_getElem _ _ hv_lt, hv_eq]
    rw [← hpt]
    by_cases hvP : v ∈ P
    · exact le_of_eq (hcopl P hP v hvP)
    · exact le_of_lt (hstrict P hP v hv_lt hvP)
  -- Step 2: Ray shooting in any nonzero direction `d` hits some `P ∈ polys`!
  have hex_pos_poly : ∀ {d : E3}, d ≠ 0 → ∃ P ∈ polys, 0 < inner ℝ (M.polyNormal P) d := by
    intro d hd
    obtain ⟨t, ht, htd⟩ := M.exists_inner_pos hM_mani hM_span hd
    rw [hM_tris, List.mem_flatMap] at ht
    obtain ⟨P, hP, htf⟩ := ht
    obtain ⟨lam, hlam_pos, hneq, _⟩ := fan_realNormal_eq_smul_polyNormal M (hcopl P hP) (hq0 P hP) htf (hfan_pos P hP t htf)
    rw [hneq, real_inner_smul_left] at htd
    exact ⟨P, hP, pos_of_mul_pos_right htd hlam_pos.le⟩
  have hray_poly : ∀ {d : E3}, d ≠ 0 →
      ∃ P ∈ polys, ∃ s : ℝ, 0 < s ∧ 0 < inner ℝ (M.polyNormal P) d ∧
        M.q0E3 + s • d ∈ M.polyHalfspaceInter polys ∧
        inner ℝ (M.polyNormal P) (M.q0E3 + s • d) = M.polyOffset P ∧
        M.q0E3 + s • d ∈ convexHull ℝ (M.polyFinset P : Set E3) := by
    intro d hd
    let posFin : Finset (List ℕ) := polys.toFinset.filter fun P => 0 < inner ℝ (M.polyNormal P) d
    have hpos_ne : posFin.Nonempty := by
      obtain ⟨P0, hP0, hlt⟩ := hex_pos_poly hd
      exact ⟨P0, Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hP0, hlt⟩⟩
    let hitTime : List ℕ → ℝ := fun P =>
      (M.polyOffset P - inner ℝ (M.polyNormal P) M.q0E3) / inner ℝ (M.polyNormal P) d
    obtain ⟨P_star, hP_mem, hP_min⟩ := Finset.exists_min_image posFin hitTime hpos_ne
    have hP_polys : P_star ∈ polys := List.mem_toFinset.mp (Finset.mem_filter.mp hP_mem).1
    have hP_pos_d : 0 < inner ℝ (M.polyNormal P_star) d := (Finset.mem_filter.mp hP_mem).2
    set s := hitTime P_star
    have hs_pos : 0 < s := div_pos (sub_pos.mpr (hq0 P_star hP_polys)) hP_pos_d
    have hyK : M.q0E3 + s • d ∈ M.polyHalfspaceInter polys := by
      intro Q hQ
      rw [inner_add_right, real_inner_smul_right]
      by_cases hQd : 0 < inner ℝ (M.polyNormal Q) d
      · have hQ_posFin : Q ∈ posFin := Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hQ, hQd⟩
        have hs_le : s ≤ hitTime Q := hP_min Q hQ_posFin
        have hmul : s * inner ℝ (M.polyNormal Q) d ≤ M.polyOffset Q - inner ℝ (M.polyNormal Q) M.q0E3 :=
          (le_div_iff₀ hQd).mp hs_le
        linarith
      · push Not at hQd; have hq := hq0 Q hQ; nlinarith
    have hyeq : inner ℝ (M.polyNormal P_star) (M.q0E3 + s • d) = M.polyOffset P_star := by
      rw [inner_add_right, real_inner_smul_right]
      dsimp only [s, hitTime]; rw [div_mul_cancel₀ _ hP_pos_d.ne']; ring
    have hy_poly := M.mem_convexHull_poly_of_mem_K_of_eq polys hpoly_valid hcopl hstrict hq0
      hfan_pos hcorner_pos hopp hP_polys hyK hyeq
    exact ⟨P_star, hP_polys, s, hs_pos, hP_pos_d, hyK, hyeq, hy_poly⟩
  -- Step 3: `convexHull ℝ M.vertSet = M.polyHalfspaceInter polys`!
  have hK : convexHull ℝ (M.vertSet : Set E3) = M.polyHalfspaceInter polys := by
    apply Set.Subset.antisymm
    · apply convexHull_min
      · intro p hp P hP; exact hpoly_le P hP p hp
      · intro x hx y hy a b ha hb hab P hP
        rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
        exact convex_comb_le ha hb hab (hx P hP) (hy P hP)
    · have he3_ne : e₃ ≠ 0 := by
        intro h
        have h2 : e₃ 2 = 0 := congrArg (· 2) h
        simp [e₃] at h2
      have hpoly_sub : ∀ P ∈ polys, convexHull ℝ (M.polyFinset P : Set E3) ⊆
          convexHull ℝ (M.vertSet : Set E3) := by
        intro P hP; apply convexHull_mono
        obtain ⟨hPlen, hPnd, hPbd⟩ := hpoly_valid P hP
        exact Finset.coe_subset.mpr (M.isFacet_of_poly hnd hPlen hPnd hPbd (hcopl P hP) (hstrict P hP) (hq0 P hP)).1
      obtain ⟨P1, hP1, s1, hs1_pos, _, _, _, hy1⟩ := hray_poly he3_ne
      obtain ⟨P2, hP2, s2, hs2_pos, _, _, _, hy2⟩ := hray_poly (neg_ne_zero.mpr he3_ne)
      have hq0_mem : M.q0E3 ∈ convexHull ℝ (M.vertSet : Set E3) := by
        have h1 := hpoly_sub P1 hP1 hy1
        have h2 := hpoly_sub P2 hP2 hy2
        have hsum_pos : 0 < s1 + s2 := by linarith
        have hcomb : (s2 / (s1 + s2)) • (M.q0E3 + s1 • e₃) +
            (s1 / (s1 + s2)) • (M.q0E3 + s2 • (-e₃)) = M.q0E3 := by
          rw [smul_add, smul_add, smul_smul, smul_smul, smul_neg]
          have hcoeff : s2 / (s1 + s2) * s1 = s1 / (s1 + s2) * s2 := by ring
          have hsum1 : s2 / (s1 + s2) + s1 / (s1 + s2) = 1 := by field_simp; ring
          calc (s2 / (s1 + s2)) • M.q0E3 + (s2 / (s1 + s2) * s1) • e₃ +
                ((s1 / (s1 + s2)) • M.q0E3 + -((s1 / (s1 + s2) * s2) • e₃))
              = (s2 / (s1 + s2) + s1 / (s1 + s2)) • M.q0E3 +
                ((s2 / (s1 + s2) * s1) • e₃ + -((s2 / (s1 + s2) * s1) • e₃)) := by
                  rw [add_smul, hcoeff]; abel
            _ = M.q0E3 := by rw [hsum1, one_smul, add_neg_cancel, add_zero]
        rw [← hcomb]
        exact convex_convexHull ℝ _ h1 h2 (div_nonneg hs2_pos.le hsum_pos.le)
          (div_nonneg hs1_pos.le hsum_pos.le) (by field_simp; ring)
      intro x hx
      by_cases hxq : x = M.q0E3
      · rw [hxq]; exact hq0_mem
      · set d := x - M.q0E3
        have hd : d ≠ 0 := sub_ne_zero.mpr hxq
        obtain ⟨P_star, hP_star, s, hs_pos, hPd_pos, _, hyeq, hy_poly⟩ := hray_poly hd
        have hy_mem := hpoly_sub P_star hP_star hy_poly
        have hs_ge1 : 1 ≤ s := by
          have hxP := hx P_star hP_star
          have h1 : inner ℝ (M.polyNormal P_star) x =
              inner ℝ (M.polyNormal P_star) M.q0E3 + inner ℝ (M.polyNormal P_star) d := by
            rw [← inner_add_right]; congr 1; dsimp [d]; abel
          rw [inner_add_right, real_inner_smul_right] at hyeq; nlinarith
        have hcomb : (1 - s⁻¹) • M.q0E3 + s⁻¹ • (M.q0E3 + s • d) = x := by
          rw [smul_add, smul_smul, inv_mul_cancel₀ hs_pos.ne', one_smul, sub_smul, one_smul]
          dsimp [d]; abel
        rw [← hcomb]
        exact convex_convexHull ℝ _ hq0_mem hy_mem
          (sub_nonneg.mpr (inv_le_one_of_one_le₀ hs_ge1)) (inv_nonneg.mpr hs_pos.le) (by ring)
  -- Step 4: `M.q0E3 ∈ interior (convexHull ℝ M.vertSet)`!
  let U : Set E3 := ⋂ P ∈ polys.toFinset, {x : E3 | inner ℝ (M.polyNormal P) x < M.polyOffset P}
  have hU_open : IsOpen U :=
    isOpen_biInter_finset fun _ _ => isOpen_lt (continuous_const.inner continuous_id) continuous_const
  have hU_sub : U ⊆ convexHull ℝ (M.vertSet : Set E3) := by
    rw [hK]; intro x hx P hP; exact le_of_lt (Set.mem_iInter₂.mp hx P (List.mem_toFinset.mpr hP))
  have hq0_int : M.q0E3 ∈ interior (convexHull ℝ (M.vertSet : Set E3)) :=
    mem_interior.mpr ⟨U, hU_sub, hU_open,
      Set.mem_iInter₂.mpr fun P hP => hq0 P (List.mem_toFinset.mp hP)⟩
  -- Step 5: Every vertex of `M.vertSet` is an extreme point of `convexHull ℝ M.vertSet`!
  have hext : ∀ p ∈ M.vertSet, p ∈ (convexHull ℝ (M.vertSet : Set E3)).extremePoints ℝ := by
    intro p hp
    have hp_mem : p ∈ M.verts.map M.toE3 := List.mem_toFinset.mp hp
    obtain ⟨pv, hpv_mem, rfl⟩ := List.mem_map.mp hp_mem
    obtain ⟨v, hv_lt, hv_eq⟩ := List.mem_iff_getElem.mp hpv_mem
    have hpv_eq : M.pt v = M.toE3 pv := by
      unfold IntMesh.pt IntMesh.ptZ; rw [list_getD_eq_getElem _ _ hv_lt, hv_eq]
    rw [← hpv_eq]
    let Pv := polys.filter fun P => P.contains v
    let Nv : E3 := (Pv.map M.polyNormal).sum
    let Cv : ℝ := inner ℝ Nv (M.pt v)
    have hinner_sum : ∀ (l : List (List ℕ)) (x : E3),
        inner ℝ (l.map M.polyNormal).sum x = (l.map fun P => inner ℝ (M.polyNormal P) x).sum := by
      intro l x; induction l with | nil => simp | cons P Ps ih => simp [inner_add_left, ih]
    have hNv_le : ∀ q ∈ M.vertSet, inner ℝ Nv q ≤ Cv := by
      intro q hq
      rw [show Cv = inner ℝ Nv (M.pt v) from rfl, hinner_sum, hinner_sum]
      apply list_sum_map_le; intro P hP
      have hPm : P ∈ polys := (List.mem_filter.mp hP).1
      have hvP : v ∈ P := List.contains_iff_mem.mp (List.mem_filter.mp hP).2
      rw [hcopl P hPm v hvP]; exact hpoly_le P hPm q hq
    have hNv_lt : ∀ q ∈ M.vertSet, q ≠ M.pt v → inner ℝ Nv q < Cv := by
      intro q hq hqne
      have hq_map : q ∈ M.verts.map M.toE3 := List.mem_toFinset.mp hq
      obtain ⟨qv, hqv_mem, rfl⟩ := List.mem_map.mp hq_map
      obtain ⟨u, hu_lt, hu_eq⟩ := List.mem_iff_getElem.mp hqv_mem
      have hqv_eq : M.pt u = M.toE3 qv := by
        unfold IntMesh.pt IntMesh.ptZ; rw [list_getD_eq_getElem _ _ hu_lt, hu_eq]
      rw [← hqv_eq] at hqne ⊢
      have huv : u ≠ v := fun h => hqne (by rw [h])
      obtain ⟨P0, hP0, hvP0, huNotP0⟩ := hsep u hu_lt v hv_lt huv
      have hP0_in : P0 ∈ Pv := List.mem_filter.mpr ⟨hP0, List.contains_iff_mem.mpr hvP0⟩
      rw [show Cv = inner ℝ Nv (M.pt v) from rfl, hinner_sum, hinner_sum]
      refine list_sum_map_lt _ _ Pv (fun P hP => ?_) ⟨P0, hP0_in, ?_⟩
      · have hPm := (List.mem_filter.mp hP).1
        have hvP := List.contains_iff_mem.mp (List.mem_filter.mp hP).2
        rw [hcopl P hPm v hvP]; exact hpoly_le P hPm (M.pt u) (M.pt_mem_vertSet hu_lt)
      · rw [hcopl P0 hP0 v hvP0]; exact hstrict P0 hP0 u hu_lt huNotP0
    have huniq : ∀ x ∈ convexHull ℝ (M.vertSet : Set E3), inner ℝ Nv x = Cv → x = M.pt v := by
      intro x hx hxe
      rw [Finset.convexHull_eq] at hx
      obtain ⟨w, hw0, hw1, rfl⟩ := hx
      rw [Finset.centerMass_eq_of_sum_1 _ id hw1] at hxe ⊢
      simp only [id_eq] at hxe ⊢
      have hdiff_sum : ∑ q ∈ M.vertSet, w q * (Cv - inner ℝ Nv q) = 0 := by
        have h1 : ∑ q ∈ M.vertSet, w q * Cv = Cv := by rw [← Finset.sum_mul, hw1, one_mul]
        have h2 : ∑ q ∈ M.vertSet, w q * inner ℝ Nv q = Cv := by
          rw [← hxe, inner_sum]; congr 1; ext q; rw [real_inner_smul_right]
        calc ∑ q ∈ M.vertSet, w q * (Cv - inner ℝ Nv q)
            = ∑ q ∈ M.vertSet, (w q * Cv - w q * inner ℝ Nv q) := by congr 1; ext q; ring
          _ = (∑ q ∈ M.vertSet, w q * Cv) - (∑ q ∈ M.vertSet, w q * inner ℝ Nv q) :=
                Finset.sum_sub_distrib _ _
          _ = 0 := by rw [h1, h2, sub_self]
      have hzero : ∀ q ∈ M.vertSet, q ≠ M.pt v → w q = 0 := by
        intro q hq hqne
        have hterm0 : w q * (Cv - inner ℝ Nv q) = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg fun r hr =>
            mul_nonneg (hw0 r hr) (sub_nonneg.mpr (hNv_le r hr))).mp hdiff_sum q hq
        have hpos : 0 < Cv - inner ℝ Nv q := sub_pos.mpr (hNv_lt q hq hqne)
        rcases mul_eq_zero.mp hterm0 with h | h; exact h; linarith
      have hwv : w (M.pt v) = 1 := by
        rw [← hw1, Finset.sum_eq_single (M.pt v)]
        · intro q hq hqne; exact hzero q hq hqne
        · intro hnot; exact absurd (M.pt_mem_vertSet hv_lt) hnot
      rw [Finset.sum_eq_single (M.pt v)]
      · rw [hwv, one_smul]
      · intro q hq hqne; rw [hzero q hq hqne, zero_smul]
      · intro hnot; exact absurd (M.pt_mem_vertSet hv_lt) hnot
    have hconv_le : ∀ x ∈ convexHull ℝ (M.vertSet : Set E3), inner ℝ Nv x ≤ Cv := by
      have hsub : convexHull ℝ (M.vertSet : Set E3) ⊆ {x : E3 | inner ℝ Nv x ≤ Cv} :=
        convexHull_min (fun q hq => hNv_le q hq) fun x hx y hy a b ha hb hab => by
          simp only [Set.mem_ofPred_eq] at hx hy ⊢
          rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
          exact convex_comb_le ha hb hab hx hy
      exact fun x hx => hsub hx
    refine ⟨subset_convexHull ℝ (M.vertSet : Set E3) (M.pt_mem_vertSet hv_lt), ?_⟩
    intro x₁ hx₁ x₂ hx₂ ⟨a, b, ha, hb, hab, hcomb⟩
    have hEq : a * inner ℝ Nv x₁ + b * inner ℝ Nv x₂ = Cv := by
      rw [show Cv = inner ℝ Nv (M.pt v) from rfl, ← hcomb, inner_add_right,
        real_inner_smul_right, real_inner_smul_right]
    exact huniq x₁ hx₁ (convex_comb_eq_left ha hb hab (hconv_le x₁ hx₁) (hconv_le x₂ hx₂) hEq)
  -- Step 6: `IsConvexPolytope M.vertSet`!
  have hPoly : IsConvexPolytope M.vertSet := by
    refine ⟨hext, ⟨M.q0E3, hq0_int⟩, fun x hx => ?_⟩
    have hK_closed : IsClosed (M.polyHalfspaceInter polys) := by
      have heq : M.polyHalfspaceInter polys =
          ⋂ P ∈ polys.toFinset, {y : E3 | inner ℝ (M.polyNormal P) y ≤ M.polyOffset P} := by
        ext y; simp [IntMesh.polyHalfspaceInter]
      rw [heq]; exact isClosed_biInter fun _ _ => isClosed_le (continuous_const.inner continuous_id) continuous_const
    rw [hK, frontier, hK_closed.closure_eq] at hx
    obtain ⟨hxK, hx_nint⟩ := hx
    have hx_notU : x ∉ U := fun hxU => hx_nint (mem_interior.mpr ⟨U, hK ▸ hU_sub, hU_open, hxU⟩)
    have hex : ∃ P ∈ polys, ¬ inner ℝ (M.polyNormal P) x < M.polyOffset P := by
      by_contra hall; push Not at hall
      exact hx_notU (Set.mem_iInter₂.mpr fun P hP => hall P (List.mem_toFinset.mp hP))
    obtain ⟨P, hP, hge⟩ := hex
    have hyeq : inner ℝ (M.polyNormal P) x = M.polyOffset P := le_antisymm (hxK P hP) (not_lt.mp hge)
    obtain ⟨hPlen, hPnd, hPbd⟩ := hpoly_valid P hP
    exact ⟨M.polyFinset P,
      M.isFacet_of_poly hnd hPlen hPnd hPbd (hcopl P hP) (hstrict P hP) (hq0 P hP),
      M.mem_convexHull_poly_of_mem_K_of_eq polys hpoly_valid hcopl hstrict hq0
        hfan_pos hcorner_pos hopp hP hxK hyeq⟩
  -- Step 7: `facets M.vertSet = M.polyFinsets polys`!
  have hFacets : facets M.vertSet = M.polyFinsets polys := by
    ext G
    constructor
    · intro hG
      have hG_f : IsFacet M.vertSet G := (Finset.mem_filter.mp hG).2
      obtain ⟨hG_sub, _, ⟨p1, hp1G, p2, hp2G, p3, hp3G, hncol⟩, n, c, hn_ne, hG_eq, hG_lt⟩ := hG_f
      set x0 : E3 := (1 / 3 : ℝ) • p1 + (1 / 3 : ℝ) • p2 + (1 / 3 : ℝ) • p3
      have hx0_conv : x0 ∈ convexHull ℝ (M.vertSet : Set E3) :=
        convexHull_mono (by
          intro z hz; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
          rw [Finset.mem_coe]; rcases hz with rfl | rfl | rfl <;> exact hG_sub ‹_›)
          (mem_convexHull_triple (by norm_num) (by norm_num) (by norm_num) (by norm_num) rfl)
      have hx0_K : x0 ∈ M.polyHalfspaceInter polys := hK ▸ hx0_conv
      have hn_le_conv : ∀ z ∈ convexHull ℝ (M.vertSet : Set E3), inner ℝ n z ≤ c := by
        have hsub : convexHull ℝ (M.vertSet : Set E3) ⊆ {z : E3 | inner ℝ n z ≤ c} :=
          convexHull_min (fun q hq => by
            by_cases hqG : q ∈ G; exact le_of_eq (hG_eq q hqG); exact le_of_lt (hG_lt q hq hqG))
            fun u hu v hv a b ha hb hab => by
              simp only [Set.mem_ofPred_eq] at hu hv ⊢
              rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
              exact convex_comb_le ha hb hab hu hv
        exact fun z hz => hsub hz
      have hx0_nint : x0 ∉ interior (convexHull ℝ (M.vertSet : Set E3)) := by
        intro hx0_in
        obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x0 hx0_in
        set y := x0 + (ε / (2 * ‖n‖)) • n
        have hn_pos : 0 < ‖n‖ := norm_pos_iff.mpr hn_ne
        have hy_ball : y ∈ Metric.ball x0 ε := by
          rw [Metric.mem_ball, dist_eq_norm]
          have hsub : y - x0 = (ε / (2 * ‖n‖)) • n := by simp [y]
          rw [hsub, norm_smul, Real.norm_of_nonneg (by positivity)]
          have : ε / (2 * ‖n‖) * ‖n‖ = ε / 2 := by field_simp
          linarith
        have hy_le := hn_le_conv y (interior_subset (hball hy_ball))
        have hx0_eq : inner ℝ n x0 = c := by
          simp only [x0, inner_add_right, real_inner_smul_right, hG_eq p1 hp1G, hG_eq p2 hp2G, hG_eq p3 hp3G]
          ring
        have hy_gt : c < inner ℝ n y := by
          dsimp only [y]
          rw [inner_add_right, real_inner_smul_right, hx0_eq, real_inner_self_eq_norm_sq]
          have : 0 < ε / (2 * ‖n‖) * ‖n‖ ^ 2 := by positivity
          linarith
        linarith
      have hx0_notU : x0 ∉ U := fun h => hx0_nint (mem_interior.mpr ⟨U, hU_sub, hU_open, h⟩)
      have hex : ∃ P ∈ polys, ¬ inner ℝ (M.polyNormal P) x0 < M.polyOffset P := by
        by_contra hall; push Not at hall
        exact hx0_notU (Set.mem_iInter₂.mpr fun P hP => hall P (List.mem_toFinset.mp hP))
      obtain ⟨P, hP, hge⟩ := hex
      have hx0_P : inner ℝ (M.polyNormal P) x0 = M.polyOffset P := le_antisymm (hx0_K P hP) (not_lt.mp hge)
      have hp1_le := hpoly_le P hP p1 (hG_sub hp1G)
      have hp2_le := hpoly_le P hP p2 (hG_sub hp2G)
      have hp3_le := hpoly_le P hP p3 (hG_sub hp3G)
      simp only [x0, inner_add_right, real_inner_smul_right] at hx0_P
      have hp1_P : inner ℝ (M.polyNormal P) p1 = M.polyOffset P := by linarith
      have hp2_P : inner ℝ (M.polyNormal P) p2 = M.polyOffset P := by linarith
      have hp3_P : inner ℝ (M.polyNormal P) p3 = M.polyOffset P := by linarith
      set w := crossR (p2 - p1) (p3 - p1)
      have hw_ne : w ≠ 0 := crossR_ne_zero_of_not_collinear hncol
      have hpar_n : n = (inner ℝ n w / ‖w‖ ^ 2) • w := by
        apply eq_smul_of_crossR_eq_zero hw_ne
        dsimp only [w]
        rw [crossR_crossR, inner_sub_left, inner_sub_left, real_inner_comm n p2,
          real_inner_comm n p1, real_inner_comm n p3, hG_eq p1 hp1G, hG_eq p2 hp2G, hG_eq p3 hp3G]
        simp
      have hpar_nP : M.polyNormal P = (inner ℝ (M.polyNormal P) w / ‖w‖ ^ 2) • w := by
        apply eq_smul_of_crossR_eq_zero hw_ne
        dsimp only [w]
        rw [crossR_crossR, inner_sub_left, inner_sub_left, real_inner_comm (M.polyNormal P) p2,
          real_inner_comm (M.polyNormal P) p1, real_inner_comm (M.polyNormal P) p3, hp1_P, hp2_P, hp3_P]
        simp
      set α := inner ℝ n w / ‖w‖ ^ 2
      set β := inner ℝ (M.polyNormal P) w / ‖w‖ ^ 2
      have hq0_nP : inner ℝ (M.polyNormal P) (M.q0E3 - p1) < 0 := by
        rw [inner_sub_right, hp1_P]; linarith [hq0 P hP]
      have hα_ne : α ≠ 0 := by intro h0; rw [h0, zero_smul] at hpar_n; exact hn_ne hpar_n
      have hβ_ne : β ≠ 0 := by
        intro h0; rw [h0, zero_smul] at hpar_nP; rw [hpar_nP, inner_zero_left] at hq0_nP; exact lt_irrefl 0 hq0_nP
      have hG_eq_P : G = M.polyFinset P := by
        obtain ⟨hPlen, hPnd, hPbd⟩ := hpoly_valid P hP
        have hPf := M.isFacet_of_poly hnd hPlen hPnd hPbd (hcopl P hP) (hstrict P hP) (hq0 P hP)
        ext x
        constructor
        · intro hxG
          have hxS := hG_sub hxG
          have hnx : inner ℝ n (x - p1) = 0 := by rw [inner_sub_right, hG_eq x hxG, hG_eq p1 hp1G, sub_self]
          rw [hpar_n, real_inner_smul_left] at hnx
          have hwx : inner ℝ w (x - p1) = 0 := (mul_eq_zero.mp hnx).resolve_left hα_ne
          have hnPx : inner ℝ (M.polyNormal P) (x - p1) = 0 := by
            rw [hpar_nP, real_inner_smul_left, hwx, mul_zero]
          rw [inner_sub_right, hp1_P, sub_eq_zero] at hnPx
          by_contra hxnot
          have hltP : inner ℝ (M.polyNormal P) x < M.polyOffset P := by
            unfold IntMesh.vertSet at hxS; rw [List.mem_toFinset, List.mem_map] at hxS
            obtain ⟨pv, hpv, rfl⟩ := hxS
            obtain ⟨v, hv_lt, hv_eq⟩ := List.mem_iff_getElem.mp hpv
            have hpt : M.pt v = M.toE3 pv := by
              unfold IntMesh.pt IntMesh.ptZ; rw [list_getD_eq_getElem _ _ hv_lt, hv_eq]
            rw [← hpt] at hxnot ⊢
            exact hstrict P hP v hv_lt (fun hvP => hxnot ((M.mem_polyFinset_iff hnd hPbd hv_lt).mpr hvP))
          linarith
        · intro hxP
          have hxS := hPf.1 hxP
          have hnPx : inner ℝ (M.polyNormal P) (x - p1) = 0 := by
            unfold IntMesh.polyFinset at hxP; rw [List.mem_toFinset, List.mem_map] at hxP
            obtain ⟨v, hv, rfl⟩ := hxP
            rw [inner_sub_right, hcopl P hP v hv, hp1_P, sub_self]
          rw [hpar_nP, real_inner_smul_left] at hnPx
          have hwx : inner ℝ w (x - p1) = 0 := (mul_eq_zero.mp hnPx).resolve_left hβ_ne
          have hnx : inner ℝ n (x - p1) = 0 := by
            rw [hpar_n, real_inner_smul_left, hwx, mul_zero]
          rw [inner_sub_right, hG_eq p1 hp1G, sub_eq_zero] at hnx
          by_contra hxnot
          linarith [hG_lt x hxS hxnot]
      rw [hG_eq_P]
      exact List.mem_toFinset.mpr (List.mem_map_of_mem hP)
    · intro hG
      unfold IntMesh.polyFinsets at hG
      rw [List.mem_toFinset, List.mem_map] at hG
      obtain ⟨P, hP, rfl⟩ := hG
      obtain ⟨hPlen, hPnd, hPbd⟩ := hpoly_valid P hP
      have hf := M.isFacet_of_poly hnd hPlen hPnd hPbd (hcopl P hP) (hstrict P hP) (hq0 P hP)
      exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hf.1, hf⟩
  -- Step 8: `(facets M.vertSet).card = polys.length`!
  have hCard : (facets M.vertSet).card = polys.length := by
    rw [hFacets]
    have hmap_nd : (polys.map M.polyFinset).Nodup := by
      rw [List.nodup_iff_injective_getElem]
      intro ⟨i, hi⟩ ⟨j, hj⟩ heq
      simp only [List.length_map] at hi hj
      simp only [List.getElem_map] at heq
      by_contra hne
      have hne' : (⟨i, hi⟩ : Fin polys.length) ≠ ⟨j, hj⟩ :=
        fun h => hne (Fin.ext (by simpa using congrArg Fin.val h))
      obtain ⟨v, hvi, hvnotj⟩ := hpoly_dist ⟨i, hi⟩ ⟨j, hj⟩ hne'
      have hv_lt := (hpoly_valid polys[i] (List.getElem_mem hi)).2.2 v hvi
      have hv_mem : M.pt v ∈ M.polyFinset polys[i] :=
        (M.mem_polyFinset_iff hnd (hpoly_valid polys[i] (List.getElem_mem hi)).2.2 hv_lt).mpr hvi
      rw [heq, M.mem_polyFinset_iff hnd (hpoly_valid polys[j] (List.getElem_mem hj)).2.2 hv_lt] at hv_mem
      exact hvnotj hv_mem
    unfold IntMesh.polyFinsets
    rw [List.toFinset_card_of_nodup hmap_nd, List.length_map]
  exact ⟨hPoly, hFacets, hCard⟩

/-! ## Section 4: Pure-Kernel Polygonal Dual-Tree Connected Development Checker -/

/-- Check whether two index polygons share at least two distinct vertex indices. -/
@[expose] def sharesPolyEdgeIdx (p1 p2 : List ℕ) : Bool :=
  decide (2 ≤ (p1.filter fun v => p2.contains v).length)

/-- Check that `tree` (`(parent, depth)` list of length `polys.length`) certifies dual
connectivity of `polys` to polygon `0`. -/
@[expose] def checkPolyDualTree (polys : List (List ℕ)) (tree : List (ℕ × ℕ)) : Bool :=
  let m := polys.length
  let ptree := BitTree.ofList polys
  let ttree := BitTree.ofList tree
  decide (0 < m) && (tree.length == m) &&
  (List.range m).all fun i =>
    let (par, dep) := ttree.getD i (0, 0)
    if i == 0 then (par == 0) && (dep == 0)
    else
      let (_, pdep) := ttree.getD par (0, 0)
      decide (par < m) && decide (pdep < dep) &&
      sharesPolyEdgeIdx (ptree.getD i []) (ptree.getD par [])

lemma dualAdj_of_sharesPolyEdgeIdx (M : IntMesh) (hnd : M.verts.Nodup)
    {p1 p2 : List ℕ} (hp1_nd : p1.Nodup)
    (hp1_bd : ∀ v ∈ p1, v < M.verts.length)
    (hp2_bd : ∀ v ∈ p2, v < M.verts.length)
    (hsh : sharesPolyEdgeIdx p1 p2 = true) :
    DualAdj (M.polyFinset p1) (M.polyFinset p2) := by
  unfold sharesPolyEdgeIdx at hsh
  simp only [decide_eq_true_eq] at hsh
  set common := p1.filter fun v => p2.contains v
  have hnd_c : common.Nodup := hp1_nd.filter _
  have h0lt : 0 < common.length := by omega
  have h1lt : 1 < common.length := by omega
  set a := common[0]'h0lt
  set b := common[1]'h1lt
  have hab : a ≠ b := fun h => by
    have hinjF : Function.Injective (fun k : Fin common.length => common[k.val]) :=
      List.nodup_iff_injective_getElem.mp hnd_c
    have h01 := @hinjF ⟨0, h0lt⟩ ⟨1, h1lt⟩ h
    simp at h01
  have ha_m := List.mem_filter.mp (List.getElem_mem h0lt)
  have hb_m := List.mem_filter.mp (List.getElem_mem h1lt)
  have ha1 : a ∈ p1 := ha_m.1
  have hb1 : b ∈ p1 := hb_m.1
  have ha2 : a ∈ p2 := List.contains_iff_mem.mp ha_m.2
  have hb2 : b ∈ p2 := List.contains_iff_mem.mp hb_m.2
  refine ⟨M.pt a, M.pt b,
    fun h => hab (M.pt_inj_of_nodup hnd (hp1_bd a ha1) (hp1_bd b hb1) h),
    (M.mem_polyFinset_iff hnd hp1_bd (hp1_bd a ha1)).mpr ha1,
    (M.mem_polyFinset_iff hnd hp1_bd (hp1_bd b hb1)).mpr hb1,
    (M.mem_polyFinset_iff hnd hp2_bd (hp2_bd a ha2)).mpr ha2,
    (M.mem_polyFinset_iff hnd hp2_bd (hp2_bd b hb2)).mpr hb2⟩

/-- **Polygonal Connected Development Existence Theorem:**
From `checkPolyDualTree polys tree = true` and `hFacets : facets M.vertSet = M.polyFinsets polys`,
constructs a connected isometric development of `facets M.vertSet`! -/
theorem IntMesh.exists_connected_development_of_polyDualTree (M : IntMesh)
    (polys : List (List ℕ)) (tree : List (ℕ × ℕ))
    (hnd : M.verts.Nodup)
    (hpoly_valid : ∀ P ∈ polys, 3 ≤ P.length ∧ P.Nodup ∧ ∀ v ∈ P, v < M.verts.length)
    (hFacets : facets M.vertSet = M.polyFinsets polys)
    (htree : checkPolyDualTree polys tree = true) :
    ∃ φ, IsDevelopment (facets M.vertSet) φ ∧ IsConnected (facets M.vertSet) φ := by
  classical
  apply exists_connected_development_of_dual_connected_planar (facets M.vertSet)
  · intro P hP
    have hf : IsFacet M.vertSet P := (Finset.mem_filter.mp hP).2
    obtain ⟨_, hcard, _, n, c, hn_ne, hEq, _⟩ := hf
    exact ⟨by omega, n, c, hn_ne, hEq⟩
  · rw [hFacets]
    unfold checkPolyDualTree at htree
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true, List.mem_range] at htree
    obtain ⟨⟨hm_pos, htree_len⟩, hall⟩ := htree
    have hstep : ∀ i (hi : i < polys.length), i ≠ 0 →
        (tree.getD i (0, 0)).1 < polys.length ∧
        (tree.getD (tree.getD i (0, 0)).1 (0, 0)).2 < (tree.getD i (0, 0)).2 ∧
        DualAdj (M.polyFinset polys[i]) (M.polyFinset (polys.getD (tree.getD i (0, 0)).1 [])) := by
      intro i hi hne0
      have h := hall i hi
      rw [BitTree.getD_ofList, BitTree.getD_ofList, BitTree.getD_ofList, BitTree.getD_ofList] at h
      simp only [hne0, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨hpar_lt, hdep_lt⟩, hsh⟩ := h
      refine ⟨hpar_lt, hdep_lt, ?_⟩
      have hpi_eq : polys.getD i [] = polys[i]'hi := list_getD_eq_getElem _ _ hi
      rw [hpi_eq] at hsh
      have hpar_eq : polys.getD (tree.getD i (0, 0)).1 [] = polys[(tree.getD i (0, 0)).1]'hpar_lt :=
        list_getD_eq_getElem _ _ hpar_lt
      rw [hpar_eq] at hsh ⊢
      exact dualAdj_of_sharesPolyEdgeIdx M hnd
        (hpoly_valid _ (List.getElem_mem hi)).2.1
        (hpoly_valid _ (List.getElem_mem hi)).2.2
        (hpoly_valid _ (List.getElem_mem hpar_lt)).2.2 hsh
    have hto0 : ∀ d (i : ℕ) (hi : i < polys.length), (tree.getD i (0, 0)).2 ≤ d →
        Relation.ReflTransGen (fun A B => A ∈ M.polyFinsets polys ∧ B ∈ M.polyFinsets polys ∧ DualAdj A B)
          (M.polyFinset polys[i]) (M.polyFinset (polys[0]'hm_pos)) := by
      intro d; induction d with
      | zero =>
        intro i hi hle
        by_cases h0 : i = 0
        · subst h0; exact Relation.ReflTransGen.refl
        · have ⟨_, hdep, _⟩ := hstep i hi h0; omega
      | succ d ih =>
        intro i hi hle
        by_cases h0 : i = 0
        · subst h0; exact Relation.ReflTransGen.refl
        · have ⟨hpar_lt, hdep, hadj⟩ := hstep i hi h0
          rw [list_getD_eq_getElem _ _ hpar_lt] at hadj
          exact Relation.ReflTransGen.head
            ⟨List.mem_toFinset.mpr (List.mem_map_of_mem (List.getElem_mem hi)),
             List.mem_toFinset.mpr (List.mem_map_of_mem (List.getElem_mem hpar_lt)), hadj⟩
            (ih _ hpar_lt (by omega))
    have hsym : ∀ A B,
        Relation.ReflTransGen (fun X Y => X ∈ M.polyFinsets polys ∧ Y ∈ M.polyFinsets polys ∧ DualAdj X Y) A B →
        Relation.ReflTransGen (fun X Y => X ∈ M.polyFinsets polys ∧ Y ∈ M.polyFinsets polys ∧ DualAdj X Y) B A := by
      intro A B h; induction h with
      | refl => exact Relation.ReflTransGen.refl
      | tail _ hxy ih =>
        obtain ⟨hX, hY, p, q, hpq, hp1, hq1, hp2, hq2⟩ := hxy
        exact Relation.ReflTransGen.head ⟨hY, hX, p, q, hpq, hp2, hq2, hp1, hq1⟩ ih
    intro A hA B hB
    unfold IntMesh.polyFinsets at hA hB
    rw [List.mem_toFinset, List.mem_map] at hA hB
    obtain ⟨PA, hPA, rfl⟩ := hA
    obtain ⟨PB, hPB, rfl⟩ := hB
    obtain ⟨iA, hiA, rfl⟩ := List.mem_iff_getElem.mp hPA
    obtain ⟨iB, hiB, rfl⟩ := List.mem_iff_getElem.mp hPB
    exact (hto0 (tree.getD iA (0, 0)).2 iA hiA le_rfl).trans
      (hsym _ _ (hto0 (tree.getD iB (0, 0)).2 iB hiB le_rfl))

end Durer

end
