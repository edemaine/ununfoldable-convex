module

public import Durer.AsymptoticCapBridge
public import Durer.AsymptoticCapBridge.LocalConcavity
public import Durer.Interval

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Topology.Order.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

public section

namespace Durer.AsymptoticCapBridge

open Durer Durer.Asymptotic Durer.Finite3D Durer.Finite3DCapBridge Durer.Interval

/-! ## Section 2: Flat-Cap `MaxFaceAngleLT` Checker, `cos` Bounds, and `h → 0⁺` Angle Transfer -/

section FlatAngleAndRegTet

/-- Pure-kernel zero-GCD check that two anisotropic `(√2, √6)` `RawRat × RawRat` vectors `u, v`
have cosine strictly greater than `c_num / c_den` (for `c_num < 0`, `c_den > 0`). -/
@[expose] def cosGtAniso26NegRaw (u v : RawRat × RawRat) (c_num : ℤ) (c_den : ℕ) : Bool :=
  let dot := dot2AnisoRaw 2 6 u v
  let nu := dot2AnisoRaw 2 6 u u
  let nv := dot2AnisoRaw 2 6 v v
  decide (c_num < 0 ∧ 0 < c_den) &&
  nu.pos && nv.pos &&
  (decide (0 ≤ dot.1) ||
    RawRat.ltB (RawRat.mul (Int.ofNat c_den * Int.ofNat c_den, 1) (RawRat.mul dot dot))
               (RawRat.mul (c_num * c_num, 1) (RawRat.mul nu nv)))

/-- Pure-kernel check that every corner of every face of `C0` in anisotropic `(√2, √6)` coordinates
`PR` has cosine strictly greater than `c_num / c_den` (`c_num < 0`, `c_den > 0`). -/
@[expose] def checkCapFlatMaxAngleAniso26 (C0 : CapComplex) (PR : Fin C0.n → RawRat × RawRat)
    (c_num : ℤ) (c_den : ℕ) : Bool :=
  (List.finRange C0.faces.length).all fun i =>
    let f := C0.faces[i]
    let pa := PR f.1; let pb := PR f.2.1; let pc := PR f.2.2
    cosGtAniso26NegRaw (sub2Raw pb pa) (sub2Raw pc pa) c_num c_den &&
    cosGtAniso26NegRaw (sub2Raw pa pb) (sub2Raw pc pb) c_num c_den &&
    cosGtAniso26NegRaw (sub2Raw pa pc) (sub2Raw pb pc) c_num c_den

private lemma cosGtAniso26NegRaw_spec {u v : RawRat × RawRat}
    (hu1 : 0 < u.1.2) (hu2 : 0 < u.2.2) (hv1 : 0 < v.1.2) (hv2 : 0 < v.2.2)
    {c_num : ℤ} {c_den : ℕ}
    (h : cosGtAniso26NegRaw u v c_num c_den = true) :
    let uE := anisoRawToE2 2 6 u
    let vE := anisoRawToE2 2 6 v
    0 < ‖uE‖ ∧ 0 < ‖vE‖ ∧
    (c_num : ℝ) / (c_den : ℝ) < inner ℝ uE vE / (‖uE‖ * ‖vE‖) := by
  intro uE vE
  unfold cosGtAniso26NegRaw at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hc_neg, hcd_pos⟩, hnu_pos⟩, hnv_pos⟩, hdot_cond⟩ := h
  have hinner_eq : ∀ (a b : RawRat × RawRat), 0 < a.1.2 → 0 < a.2.2 → 0 < b.1.2 → 0 < b.2.2 →
      inner ℝ (anisoRawToE2 2 6 a) (anisoRawToE2 2 6 b) = (dot2AnisoRaw 2 6 a b).toR := by
    intro a b ha1 ha2 hb1 hb2
    rw [e2_inner, dot2AnisoRaw_toR 2 6 ha1 ha2 hb1 hb2]
    simp only [anisoRawToE2, mkE2_apply_zero, mkE2_apply_one, Nat.cast_ofNat]
    have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    have h6 : Real.sqrt 6 * Real.sqrt 6 = 6 := Real.mul_self_sqrt (by norm_num)
    have hmul : (Real.sqrt 2 * a.1.toR) * (Real.sqrt 2 * b.1.toR) +
        (Real.sqrt 6 * a.2.toR) * (Real.sqrt 6 * b.2.toR) =
        (Real.sqrt 2 * Real.sqrt 2) * a.1.toR * b.1.toR +
        (Real.sqrt 6 * Real.sqrt 6) * a.2.toR * b.2.toR := by ring
    rw [hmul, h2, h6]
  have hdot_eq : inner ℝ uE vE = (dot2AnisoRaw 2 6 u v).toR := hinner_eq u v hu1 hu2 hv1 hv2
  have hnu_eq : ‖uE‖ ^ 2 = (dot2AnisoRaw 2 6 u u).toR := by
    rw [← real_inner_self_eq_norm_sq]; exact hinner_eq u u hu1 hu2 hu1 hu2
  have hnv_eq : ‖vE‖ ^ 2 = (dot2AnisoRaw 2 6 v v).toR := by
    rw [← real_inner_self_eq_norm_sq]; exact hinner_eq v v hv1 hv2 hv1 hv2
  have hu_pos : 0 < ‖uE‖ := by
    have hp := RawRat.pos_sound hnu_pos; rw [← hnu_eq] at hp; nlinarith [norm_nonneg uE]
  have hv_pos : 0 < ‖vE‖ := by
    have hp := RawRat.pos_sound hnv_pos; rw [← hnv_eq] at hp; nlinarith [norm_nonneg vE]
  refine ⟨hu_pos, hv_pos, ?_⟩
  have hcdR : (0 : ℝ) < (c_den : ℝ) := Nat.cast_pos.mpr hcd_pos
  have hcR : (c_num : ℝ) < 0 := by exact_mod_cast hc_neg
  rw [div_lt_div_iff₀ hcdR (mul_pos hu_pos hv_pos)]
  rcases hdot_cond with hnn | hlt
  · have hdot_nn : 0 ≤ inner ℝ uE vE := by
      rw [hdot_eq]; unfold RawRat.toR
      have hd1 : (0 : ℝ) ≤ (dot2AnisoRaw 2 6 u v).1 := by exact_mod_cast hnn
      exact div_nonneg hd1 (Nat.cast_nonneg _)
    have hLHS : (c_num : ℝ) * (‖uE‖ * ‖vE‖) < 0 := mul_neg_of_neg_of_pos hcR (mul_pos hu_pos hv_pos)
    have hRHS : 0 ≤ inner ℝ uE vE * (c_den : ℝ) := mul_nonneg hdot_nn hcdR.le
    linarith
  · have hltR := RawRat.ltB_sound hlt
    rw [RawRat.toR_mul, RawRat.toR_mul, RawRat.toR_mul, RawRat.toR_mul,
      ← hdot_eq, ← hnu_eq, ← hnv_eq] at hltR
    simp only [RawRat.toR, Int.cast_mul, Int.ofNat_eq_natCast, Int.cast_natCast, Nat.cast_one, div_one] at hltR
    have hsq_lt : (inner ℝ uE vE * (c_den : ℝ)) ^ 2 < ((c_num : ℝ) * (‖uE‖ * ‖vE‖)) ^ 2 := by
      nlinarith
    have hLHS : (c_num : ℝ) * (‖uE‖ * ‖vE‖) < 0 := mul_neg_of_neg_of_pos hcR (mul_pos hu_pos hv_pos)
    nlinarith

/-- Soundness of `checkCapFlatMaxAngleAniso26`: every face corner of `regTetBasePt ∘ baryQ`
at `h = 0` has nonzero edge vectors and angle strictly less than `θ`. -/
theorem cap0_flat_angle_lt_of_check (C0 : CapComplex)
    (baryR : Fin C0.n → RawRat × RawRat × RawRat)
    (hbden : ∀ v : Fin C0.n, 0 < (baryR v).1.2 ∧ 0 < (baryR v).2.1.2 ∧ 0 < (baryR v).2.2.2)
    (hsum : ∀ v : Fin C0.n, (baryR v).1.toQ + (baryR v).2.1.toQ + (baryR v).2.2.toQ = 1)
    {θ : ℝ} (hθ0 : 0 ≤ θ) (hθpi : θ ≤ Real.pi)
    {c_num : ℤ} {c_den : ℕ}
    (hcos : Real.cos θ ≤ (c_num : ℝ) / (c_den : ℝ))
    (hchk : checkCapFlatMaxAngleAniso26 C0 (fun v => baryToPQRaw (baryR v)) c_num c_den = true) :
    let basePt : Fin C0.n → E3 := fun v =>
      regTetBasePt ((baryR v).1.toQ, (baryR v).2.1.toQ, (baryR v).2.2.toQ)
    ∀ i : C0.FaceIdx,
      let a := C0.faces[i].1; let b := C0.faces[i].2.1; let c := C0.faces[i].2.2
      (basePt b - basePt a ≠ 0 ∧ basePt c - basePt a ≠ 0 ∧ basePt c - basePt b ≠ 0) ∧
      InnerProductGeometry.angle (basePt b - basePt a) (basePt c - basePt a) < θ ∧
      InnerProductGeometry.angle (basePt a - basePt b) (basePt c - basePt b) < θ ∧
      InnerProductGeometry.angle (basePt a - basePt c) (basePt b - basePt c) < θ := by
  intro basePt i
  have hPR_den : ∀ v : Fin C0.n, 0 < (baryToPQRaw (baryR v)).1.2 ∧ 0 < (baryToPQRaw (baryR v)).2.2 := fun v =>
    ⟨Nat.mul_pos (hbden v).2.2 (hbden v).2.1, Nat.mul_pos (hbden v).1 (by decide)⟩
  -- Orthonormal frame `regTetFrame0` at `s = 0` is an affine isometry from `E2` to face 0 of regular tet!
  have hbase_eq : ∀ v : Fin C0.n,
      basePt v = regTetFrame0.embed 0 (anisoRawToE2 2 6 (baryToPQRaw (baryR v))) 0 := by
    intro v
    have he := regTetFrame0_embed_eq_cap0Pt ((baryR v).1.toQ, (baryR v).2.1.toQ, (baryR v).2.2.toQ) 0 0 (hsum v)
    simp only [zero_mul, Rat.cast_zero, regTetCap0Pt, zero_smul, add_zero] at he
    have hpq : anisoRawToE2 2 6 (baryToPQRaw (baryR v)) =
        mkE2 (Real.sqrt 2 * ((baryToPQ ((baryR v).1.toQ, (baryR v).2.1.toQ, (baryR v).2.2.toQ)).1 : ℝ))
             (Real.sqrt 6 * ((baryToPQ ((baryR v).1.toQ, (baryR v).2.1.toQ, (baryR v).2.2.toQ)).2 : ℝ)) := by
      apply e2_ext
      · simp only [anisoRawToE2, baryToPQRaw, baryToPQ, mkE2_apply_zero,
          RawRat.toR_sub (hbden v).2.2 (hbden v).2.1, RawRat.toQ_cast, Rat.cast_sub]; norm_num
      · simp only [anisoRawToE2, baryToPQRaw, baryToPQ, mkE2_apply_one]
        rw [RawRat.toR_sub (hbden v).1 (show 0 < ((1, 3) : RawRat).2 by decide),
          Rat.cast_sub, RawRat.toQ_cast]; norm_num [RawRat.toR]
    rw [hpq]; exact he.symm
  have hdiff_inner : ∀ u v w : Fin C0.n,
      inner ℝ (basePt v - basePt u) (basePt w - basePt u) =
        inner ℝ (anisoRawToE2 2 6 (sub2Raw (baryToPQRaw (baryR v)) (baryToPQRaw (baryR u))))
                (anisoRawToE2 2 6 (sub2Raw (baryToPQRaw (baryR w)) (baryToPQRaw (baryR u)))) := by
    intro u v w
    rw [hbase_eq u, hbase_eq v, hbase_eq w]
    have hsub : ∀ p q : E2, regTetFrame0.embed 0 p 0 - regTetFrame0.embed 0 q 0 =
        (p 0 - q 0) • regTetFrame0.e1 + (p 1 - q 1) • regTetFrame0.e2 := by
      intro p q; unfold CapFrame.embed; simp only [mul_zero, zero_smul, add_zero, sub_smul]; abel
    rw [hsub, hsub]
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      regTetFrame0.inner_e1_self, regTetFrame0.inner_e2_self, regTetFrame0.inner_e1_e2,
      regTetFrame0.inner_e2_e1, mul_one, mul_zero, add_zero, zero_add]
    rw [e2_inner]
    simp only [anisoRawToE2, sub2Raw, mkE2_apply_zero, mkE2_apply_one,
      RawRat.toR_sub (hPR_den _).1 (hPR_den _).1, RawRat.toR_sub (hPR_den _).2 (hPR_den _).2]
    ring
  have hdiff_norm : ∀ u v : Fin C0.n,
      ‖basePt v - basePt u‖ = ‖anisoRawToE2 2 6 (sub2Raw (baryToPQRaw (baryR v)) (baryToPQRaw (baryR u)))‖ := by
    intro u v
    have hsq : ‖basePt v - basePt u‖ ^ 2 =
        ‖anisoRawToE2 2 6 (sub2Raw (baryToPQRaw (baryR v)) (baryToPQRaw (baryR u)))‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
      exact hdiff_inner u v v
    nlinarith [norm_nonneg (basePt v - basePt u),
      norm_nonneg (anisoRawToE2 2 6 (sub2Raw (baryToPQRaw (baryR v)) (baryToPQRaw (baryR u))))]
  have hcorner : ∀ (p q r : Fin C0.n),
      cosGtAniso26NegRaw (sub2Raw (baryToPQRaw (baryR q)) (baryToPQRaw (baryR p)))
                         (sub2Raw (baryToPQRaw (baryR r)) (baryToPQRaw (baryR p))) c_num c_den = true →
      basePt q - basePt p ≠ 0 ∧ basePt r - basePt p ≠ 0 ∧
      InnerProductGeometry.angle (basePt q - basePt p) (basePt r - basePt p) < θ := by
    intro p q r hc
    have hspec := cosGtAniso26NegRaw_spec
      (Nat.mul_pos (hPR_den q).1 (hPR_den p).1) (Nat.mul_pos (hPR_den q).2 (hPR_den p).2)
      (Nat.mul_pos (hPR_den r).1 (hPR_den p).1) (Nat.mul_pos (hPR_den r).2 (hPR_den p).2) hc
    have hnq : 0 < ‖basePt q - basePt p‖ := by rw [hdiff_norm]; exact hspec.1
    have hnr : 0 < ‖basePt r - basePt p‖ := by rw [hdiff_norm]; exact hspec.2.1
    refine ⟨norm_pos_iff.mp hnq, norm_pos_iff.mp hnr, ?_⟩
    unfold InnerProductGeometry.angle
    rw [hdiff_inner p q r, hdiff_norm p q, hdiff_norm p r, ← Real.arccos_cos hθ0 hθpi]
    exact Real.arccos_lt_arccos (Real.neg_one_le_cos θ) (lt_of_le_of_lt hcos hspec.2.2)
      (div_le_one_of_le₀ (real_inner_le_norm _ _) (mul_nonneg (norm_nonneg _) (norm_nonneg _)))
  have hi := List.all_eq_true.mp hchk i (List.mem_finRange i)
  simp only [Bool.and_eq_true] at hi
  have hc1 := hcorner C0.faces[i].1 C0.faces[i].2.1 C0.faces[i].2.2 hi.1.1
  have hc2 := hcorner C0.faces[i].2.1 C0.faces[i].1 C0.faces[i].2.2 hi.1.2
  have hc3 := hcorner C0.faces[i].2.2 C0.faces[i].1 C0.faces[i].2.1 hi.2
  exact ⟨⟨hc1.1, hc1.2.1, hc2.2.1⟩, hc1.2.2, hc2.2.2, hc3.2.2⟩

/-- Verified cosine bound: `Real.cos (152 * Real.pi / 180) ≤ -8829 / 10000`. -/
theorem cos_152_deg_le : Real.cos (152 * Real.pi / 180) ≤ ((-8829 : ℤ) : ℝ) / (10000 : ℕ) := by
  have hpi := mem_piIval 64 20 8
  have hth : Mem 64 (152 * Real.pi / 180) (((piIval 64 20 8).scaleNat 152).divNat 180) := by
    have h1 := (hpi.scaleNat 152).divNat (by decide : 0 < 180)
    simpa [mul_div_assoc] using h1
  have hcos := hth.cosOnZeroPi 16 hpi (by decide +kernel) (by decide +kernel)
  have hrat := mem_ofRat 64 (-8829) (by decide : 0 < 10000)
  exact hcos.le_of_hi_le_lo hrat (by decide +kernel)

/-- Verified tighter cosine bound: `Real.cos (3037 * Real.pi / 3600) ≤ -88171 / 100000` (`151.85°`). -/
theorem cos_15185_deg_le : Real.cos (3037 * Real.pi / 3600) ≤ ((-88171 : ℤ) : ℝ) / (100000 : ℕ) := by
  have hpi := mem_piIval 64 20 8
  have hth : Mem 64 (3037 * Real.pi / 3600) (((piIval 64 20 8).scaleNat 3037).divNat 3600) := by
    have h1 := (hpi.scaleNat 3037).divNat (by decide : 0 < 3600)
    simpa [mul_div_assoc] using h1
  have hcos := hth.cosOnZeroPi 16 hpi (by decide +kernel) (by decide +kernel)
  have hrat := mem_ofRat 64 (-88171) (by decide : 0 < 100000)
  exact hcos.le_of_hi_le_lo hrat (by decide +kernel)

private lemma tetIso_angle (k : Fin 4) (u v : E3) :
    InnerProductGeometry.angle (tetIso k u) (tetIso k v) = InnerProductGeometry.angle u v := by
  unfold InnerProductGeometry.angle
  have hnu : ‖tetIso k u‖ = ‖u‖ := by
    have hsq : ‖tetIso k u‖ ^ 2 = ‖u‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, tetIso_inner]
    nlinarith [norm_nonneg (tetIso k u), norm_nonneg u]
  have hnv : ‖tetIso k v‖ = ‖v‖ := by
    have hsq : ‖tetIso k v‖ ^ 2 = ‖v‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, tetIso_inner]
    nlinarith [norm_nonneg (tetIso k v), norm_nonneg v]
  rw [tetIso_inner, hnu, hnv]

private lemma continuousAt_angle_of_ne_zero {f g : ℝ → E3} {h0 : ℝ}
    (hf : Continuous f) (hg : Continuous g) (hf0 : f h0 ≠ 0) (hg0 : g h0 ≠ 0) :
    ContinuousAt (fun h => InnerProductGeometry.angle (f h) (g h)) h0 := by
  unfold InnerProductGeometry.angle
  have hden : ‖f h0‖ * ‖g h0‖ ≠ 0 := mul_ne_zero (norm_ne_zero_iff.mpr hf0) (norm_ne_zero_iff.mpr hg0)
  exact Real.continuous_arccos.continuousAt.comp
    ((hf.inner hg).continuousAt.div ((hf.norm.mul hg.norm).continuousAt) hden)

private lemma angle_lt_open_at_zero {u v : ℝ → E3} {θ : ℝ}
    (hu : Continuous u) (hv : Continuous v)
    (hu0 : u 0 ≠ 0) (hv0 : v 0 ≠ 0)
    (hang0 : InnerProductGeometry.angle (u 0) (v 0) < θ) :
    ∃ h1 > 0, ∀ h : ℝ, 0 < h → h ≤ h1 → InnerProductGeometry.angle (u h) (v h) < θ := by
  have hc := continuousAt_angle_of_ne_zero hu hv hu0 hv0
  have hnhds : {h : ℝ | InnerProductGeometry.angle (u h) (v h) < θ} ∈ nhds (0 : ℝ) :=
    hc.preimage_mem_nhds (Iio_mem_nhds hang0)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hnhds
  refine ⟨ε / 2, by positivity, fun h hh0 hh => hball ?_⟩
  rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hh0]; linarith

private lemma regTet_exists_other_tetRim (k0 r : Fin 4) :
    ∃ k : Fin 4, k ≠ k0 ∧ r.val ∈ canonTetRim k := by revert k0 r; decide

private lemma regTet_checkNormalsSpan3_aux (M : IntMesh) (f0 g1 g2 : ℕ × ℕ × ℕ)
    (rest : List (ℕ × ℕ × ℕ))
    (hM_cons : M.tris = f0 :: rest)
    (hg1_mem : g1 ∈ rest) (hg2_mem : g2 ∈ rest)
    (hdet3 : inner ℝ (crossR (M.realNormal f0) (M.realNormal g1)) (M.realNormal g2) ≠ 0) :
    M.checkNormalsSpan3 = true := by
  have hsc_ne : ((M.scale : ℝ)⁻¹ * (M.scale : ℝ)⁻¹) ≠ 0 :=
    mul_ne_zero (inv_ne_zero M.scale_pos_real.ne') (inv_ne_zero M.scale_pos_real.ne')
  have hcrossZ_ne_iff : ∀ a b : ℕ × ℕ × ℕ,
      (crossZ (M.faceNormal a) (M.faceNormal b) != (0, 0, 0)) = true ↔
        crossR (M.realNormal a) (M.realNormal b) ≠ 0 := fun a b => by
    rw [bne_iff_ne, M.realNormal_eq_smul_faceNormal a, M.realNormal_eq_smul_faceNormal b,
      crossR_smul_left, crossR_smul_right, smul_smul, crossR_toE3Raw]
    have hsc2 : (((M.scale : ℝ)⁻¹ * (M.scale : ℝ)⁻¹) * ((M.scale : ℝ)⁻¹ * (M.scale : ℝ)⁻¹)) ≠ 0 :=
      mul_ne_zero hsc_ne hsc_ne
    constructor
    · intro hne h0; exact hne (toE3Raw_injective (by rw [(smul_eq_zero.mp h0).resolve_left hsc2, E3_ext_iff]; simp))
    · intro hne h0; apply hne; rw [h0]
      have : toE3Raw (0, 0, 0) = 0 := by rw [E3_ext_iff]; simp
      rw [this, smul_zero]
  have hdotZ_ne_iff : ∀ a b c : ℕ × ℕ × ℕ,
      (dotZ (crossZ (M.faceNormal a) (M.faceNormal b)) (M.faceNormal c) != 0) = true ↔
        inner ℝ (crossR (M.realNormal a) (M.realNormal b)) (M.realNormal c) ≠ 0 := fun a b c => by
    rw [bne_iff_ne, M.realNormal_eq_smul_faceNormal a, M.realNormal_eq_smul_faceNormal b,
      M.realNormal_eq_smul_faceNormal c, crossR_smul_left, crossR_smul_right, smul_smul,
      crossR_toE3Raw, real_inner_smul_left, real_inner_smul_right, inner_toE3Raw]
    have hsc3 : (((M.scale : ℝ)⁻¹ * (M.scale : ℝ)⁻¹) * ((M.scale : ℝ)⁻¹ * (M.scale : ℝ)⁻¹)) ≠ 0 :=
      mul_ne_zero hsc_ne hsc_ne
    constructor
    · intro hne h0
      have h1 : (dotZ (crossZ (M.faceNormal a) (M.faceNormal b)) (M.faceNormal c) : ℝ) = 0 := by
        rcases mul_eq_zero.mp h0 with h | h
        · exact absurd h hsc3
        · exact (mul_eq_zero.mp h).resolve_left hsc_ne
      exact hne (Int.cast_eq_zero.mp h1)
    · intro hne h0; apply hne; rw [h0]; simp
  unfold IntMesh.checkNormalsSpan3; rw [hM_cons]; simp only [BitTree.getD_ofList]
  change (match rest.find? (fun f1 => crossZ (M.faceNormal f0) (M.faceNormal f1) != (0, 0, 0)) with
    | none => false
    | some f1 => rest.any (fun f2 => dotZ (crossZ (M.faceNormal f0) (M.faceNormal f1)) (M.faceNormal f2) != 0)) = true
  have hg1_cr : crossR (M.realNormal f0) (M.realNormal g1) ≠ 0 := by
    intro h0; rw [h0, inner_zero_left] at hdet3; exact hdet3 rfl
  cases hfind : rest.find? (fun f1 => crossZ (M.faceNormal f0) (M.faceNormal f1) != (0, 0, 0)) with
  | none => exact absurd ((hcrossZ_ne_iff f0 g1).mpr hg1_cr) (List.find?_eq_none.mp hfind g1 hg1_mem)
  | some f1 =>
    have hf1_cr : crossR (M.realNormal f0) (M.realNormal f1) ≠ 0 :=
      (hcrossZ_ne_iff f0 f1).mp (List.find?_some (p := fun x => crossZ (M.faceNormal f0) (M.faceNormal x) != (0, 0, 0)) hfind)
    rw [List.any_eq_true]; set w := crossR (M.realNormal f0) (M.realNormal f1)
    have hw0 : inner ℝ (M.realNormal f0) w = 0 := by rw [real_inner_comm]; exact inner_crossR_left _ _
    by_cases h1 : inner ℝ w (M.realNormal g1) ≠ 0
    · exact ⟨g1, hg1_mem, (hdotZ_ne_iff f0 f1 g1).mpr h1⟩
    · by_cases h2 : inner ℝ w (M.realNormal g2) ≠ 0
      · exact ⟨g2, hg2_mem, (hdotZ_ne_iff f0 f1 g2).mpr h2⟩
      · exfalso; push Not at h1 h2
        have hcr := cramer_crossR (M.realNormal f0) (M.realNormal g1) (M.realNormal g2) w
        have h1' : inner ℝ (M.realNormal g1) w = 0 := by rw [real_inner_comm]; exact h1
        have h2' : inner ℝ (M.realNormal g2) w = 0 := by rw [real_inner_comm]; exact h2
        rw [hw0, h1', h2'] at hcr; simp only [zero_smul, add_zero] at hcr
        have hdet_eq : inner ℝ (M.realNormal f0) (crossR (M.realNormal g1) (M.realNormal g2)) =
            inner ℝ (crossR (M.realNormal f0) (M.realNormal g1)) (M.realNormal g2) := by
          rw [inner_E3, inner_E3]; simp [crossR]; ring
        rw [hdet_eq] at hcr; exact hf1_cr ((smul_eq_zero.mp hcr).resolve_left hdet3)

private lemma regTet_maxFaceAngleLT_aux (M : IntMesh) (C0 : CapComplex)
    (baryQ : Fin C0.n → ℚ × ℚ × ℚ) (ZQ : Fin C0.n → ℚ)
    (vmaps : Fin 4 → List ℕ) (h θ : ℝ)
    (hM_struct : M.checkStructure = true)
    (hM_conv : ∀ t ∈ M.tris, checkFaceConvexAt M.verts (M.ptZ t.1) (M.ptZ t.2.1) (M.ptZ t.2.2) = true)
    (hmem_tris : ∀ t ∈ M.tris, ∃ (k : Fin 4) (i : C0.FaceIdx), t = mapCapFace (vmaps k) C0.faces[i])
    (hpt_vmap : ∀ (k : Fin 4) (v : Fin C0.n),
      M.pt ((vmaps k).getD v.val 0) = tetIso k (regTetCap0Pt (baryQ v) (ZQ v) h))
    (hang : ∀ i : C0.FaceIdx,
      let pa := regTetCap0Pt (baryQ C0.faces[i].1) (ZQ C0.faces[i].1) h
      let pb := regTetCap0Pt (baryQ C0.faces[i].2.1) (ZQ C0.faces[i].2.1) h
      let pc := regTetCap0Pt (baryQ C0.faces[i].2.2) (ZQ C0.faces[i].2.2) h
      InnerProductGeometry.angle (pb - pa) (pc - pa) < θ ∧
      InnerProductGeometry.angle (pa - pb) (pc - pb) < θ ∧
      InnerProductGeometry.angle (pa - pc) (pb - pc) < θ) :
    MaxFaceAngleLT (faces M.vertSet) θ := by
  rw [M.faces_eq_faceFinsets_of_checks hM_struct hM_conv]
  intro T hT p hp q hq r hr hpq hpr hqr
  rw [IntMesh.faceFinsets, List.mem_toFinset, List.mem_map] at hT
  obtain ⟨t, ht, rfl⟩ := hT
  obtain ⟨k, i, rfl⟩ := hmem_tris t ht
  have hang_i := hang i
  have ha_eq : M.pt (mapCapFace (vmaps k) C0.faces[i]).1 =
      tetIso k (regTetCap0Pt (baryQ C0.faces[i].1) (ZQ C0.faces[i].1) h) := hpt_vmap k C0.faces[i].1
  have hb_eq : M.pt (mapCapFace (vmaps k) C0.faces[i]).2.1 =
      tetIso k (regTetCap0Pt (baryQ C0.faces[i].2.1) (ZQ C0.faces[i].2.1) h) := hpt_vmap k C0.faces[i].2.1
  have hc_eq : M.pt (mapCapFace (vmaps k) C0.faces[i]).2.2 =
      tetIso k (regTetCap0Pt (baryQ C0.faces[i].2.2) (ZQ C0.faces[i].2.2) h) := hpt_vmap k C0.faces[i].2.2
  simp only [IntMesh.triFinset, Finset.mem_insert, Finset.mem_singleton] at hp hq hr
  rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl <;> rcases hr with rfl | rfl | rfl
  all_goals first
    | exact absurd rfl hpq
    | exact absurd rfl hpr
    | exact absurd rfl hqr
    | (rw [ha_eq, hb_eq, hc_eq, ← tetIso_sub, ← tetIso_sub, tetIso_angle]; exact hang_i.1)
    | (rw [InnerProductGeometry.angle_comm, ha_eq, hb_eq, hc_eq, ← tetIso_sub, ← tetIso_sub, tetIso_angle]; exact hang_i.1)
    | (rw [ha_eq, hb_eq, hc_eq, ← tetIso_sub, ← tetIso_sub, tetIso_angle]; exact hang_i.2.1)
    | (rw [InnerProductGeometry.angle_comm, ha_eq, hb_eq, hc_eq, ← tetIso_sub, ← tetIso_sub, tetIso_angle]; exact hang_i.2.1)
    | (rw [ha_eq, hb_eq, hc_eq, ← tetIso_sub, ← tetIso_sub, tetIso_angle]; exact hang_i.2.2)
    | (rw [InnerProductGeometry.angle_comm, ha_eq, hb_eq, hc_eq, ← tetIso_sub, ← tetIso_sub, tetIso_angle]; exact hang_i.2.2)

set_option maxHeartbeats 2400000 in
/-- **4-Cap Regular Tetrahedron `h → 0⁺` Asymptotic Counterexample with `MaxFaceAngleLT`:**
Identical to `regTet_asymptotic_counterexample`, plus a flat (`h = 0`) angle hypothesis on `cap0`,
simultaneously certifying `MaxFaceAngleLT (faces S) θ` for the constructed rational polyhedron `S`! -/
theorem regTet_asymptotic_counterexample_with_angle
    (C0 : CapComplex) (_hRim3 : C0.nRim = 3) (hIntPos : 3 < C0.n)
    (baryQ : Fin C0.n → ℚ × ℚ × ℚ) (ZQ : Fin C0.n → ℚ)
    (dualTree : List (ℕ × ℕ)) (d : ℕ) (hd3 : 3 ≤ d) (θ : ℝ)
    (htrisValid : (canonTetTris C0).all (fun (a, b, c) =>
      let nV := 4 + 4 * (C0.n - 3)
      decide (a < nV) && decide (b < nV) && decide (c < nV) &&
      decide (a ≠ b) && decide (b ≠ c) && decide (c ≠ a)) = true)
    (hclosed : let sf := msort lePairNat (fwdEdges (canonTetTris C0))
      let sr := msort lePairNat (revEdges (canonTetTris C0))
      isStrictlySorted ltPairNat sf && (sf == sr) = true)
    (hminDeg : checkMinDegree (4 + 4 * (C0.n - 3)) (canonTetTris C0) d = true)
    (hdualTree : checkDualTree (canonTetTris C0) dualTree = true)
    (hpart4 : checkFourCapPartitionTris (canonTetTris C0) (fun _ => C0) (canonTetVmap C0.n) = true)
    (hbary_rim0 : baryQ ⟨0, by omega⟩ = (1, 0, 0))
    (hbary_rim1 : baryQ ⟨1, by omega⟩ = (0, 1, 0))
    (hbary_rim2 : baryQ ⟨2, by omega⟩ = (0, 0, 1))
    (hZ_rim0 : ZQ ⟨0, by omega⟩ = 0)
    (hZ_rim1 : ZQ ⟨1, by omega⟩ = 0)
    (hZ_rim2 : ZQ ⟨2, by omega⟩ = 0)
    (hbary_sum : ∀ v : Fin C0.n, (baryQ v).1 + (baryQ v).2.1 + (baryQ v).2.2 = 1)
    (hbary_int : ∀ v : Fin C0.n, 3 ≤ v.val →
      0 < (baryQ v).1 ∧ 0 < (baryQ v).2.1 ∧ 0 < (baryQ v).2.2 ∧ 0 < ZQ v)
    (hbary_inj : Function.Injective baryQ)
    (hface_ccw : ∀ i : C0.FaceIdx,
      0 < baryDet2 (baryQ C0.faces[i].1) (baryQ C0.faces[i].2.1) (baryQ C0.faces[i].2.2))
    (hconcave : ∀ i : C0.FaceIdx, ∀ q : Fin C0.n,
      q ≠ C0.faces[i].1 → q ≠ C0.faces[i].2.1 → q ≠ C0.faces[i].2.2 →
      baryDet3 (baryQ C0.faces[i].1) (ZQ C0.faces[i].1)
               (baryQ C0.faces[i].2.1) (ZQ C0.faces[i].2.1)
               (baryQ C0.faces[i].2.2) (ZQ C0.faces[i].2.2)
               (baryQ q) (ZQ q) < 0)
    (hflat_ang : ∀ i : C0.FaceIdx,
      let a := C0.faces[i].1; let b := C0.faces[i].2.1; let c := C0.faces[i].2.2
      (regTetBasePt (baryQ b) - regTetBasePt (baryQ a) ≠ 0 ∧
       regTetBasePt (baryQ c) - regTetBasePt (baryQ a) ≠ 0 ∧
       regTetBasePt (baryQ c) - regTetBasePt (baryQ b) ≠ 0) ∧
      InnerProductGeometry.angle (regTetBasePt (baryQ b) - regTetBasePt (baryQ a))
                                 (regTetBasePt (baryQ c) - regTetBasePt (baryQ a)) < θ ∧
      InnerProductGeometry.angle (regTetBasePt (baryQ a) - regTetBasePt (baryQ b))
                                 (regTetBasePt (baryQ c) - regTetBasePt (baryQ b)) < θ ∧
      InnerProductGeometry.angle (regTetBasePt (baryQ a) - regTetBasePt (baryQ c))
                                 (regTetBasePt (baryQ b) - regTetBasePt (baryQ c)) < θ)
    (hcap0_noNet : ∃ s₀ : ℝ, 0 < s₀ ∧ ∀ s : ℝ, 0 < s → s ≤ s₀ →
      ∀ ψ, ¬ IsNet (C0.faceFinsets (fun v => regTetCap0Pt (baryQ v) (ZQ v) (s / Real.sqrt 3))) ψ) :
    ∃ S : Finset E3, S.card = 4 + 4 * (C0.n - 3) ∧ IsRationalPolytope S ∧
      IsTriangulatedPolytope S ∧ (faces S).card = 4 * C0.faces.length ∧
      MinVertexDegreeGE S d ∧ MaxFaceAngleLT (faces S) θ ∧ HasNoNet (faces S) := by
  -- Notice: we can first find a uniform `h_ang > 0` where all 3 corners of every cap-0 face have angle `< θ`
  -- for all `0 < h ≤ h_ang`, and tighten `s₀` inside `hcap0_noNet` — WAIT: `regTet_asymptotic_counterexample`
  -- doesn't expose its chosen `h`, so we prove `∃ h_ang > 0` and construct the `IntMesh` directly!
  -- Actually, even cleaner: factor out `h_ang` AND reuse `hcond_ang` in a concise copy of the `h`-selection!
  classical
  have hcont_cap0 : ∀ v : Fin C0.n, Continuous (fun h : ℝ => regTetCap0Pt (baryQ v) (ZQ v) h) := by
    intro v; unfold regTetCap0Pt; fun_prop
  have hcond_ang : ∀ i : C0.FaceIdx, ∃ h1 > 0, ∀ h : ℝ, 0 < h → h ≤ h1 →
      let pa := regTetCap0Pt (baryQ C0.faces[i].1) (ZQ C0.faces[i].1) h
      let pb := regTetCap0Pt (baryQ C0.faces[i].2.1) (ZQ C0.faces[i].2.1) h
      let pc := regTetCap0Pt (baryQ C0.faces[i].2.2) (ZQ C0.faces[i].2.2) h
      InnerProductGeometry.angle (pb - pa) (pc - pa) < θ ∧
      InnerProductGeometry.angle (pa - pb) (pc - pb) < θ ∧
      InnerProductGeometry.angle (pa - pc) (pb - pc) < θ := by
    intro i
    have hfa := hflat_ang i
    have h0_eq : ∀ v : Fin C0.n, regTetCap0Pt (baryQ v) (ZQ v) 0 = regTetBasePt (baryQ v) := by
      intro v; simp [regTetCap0Pt]
    have hba0 : regTetCap0Pt (baryQ C0.faces[i].2.1) (ZQ C0.faces[i].2.1) 0 -
        regTetCap0Pt (baryQ C0.faces[i].1) (ZQ C0.faces[i].1) 0 ≠ 0 := by
      rw [h0_eq, h0_eq]; exact hfa.1.1
    have hca0 : regTetCap0Pt (baryQ C0.faces[i].2.2) (ZQ C0.faces[i].2.2) 0 -
        regTetCap0Pt (baryQ C0.faces[i].1) (ZQ C0.faces[i].1) 0 ≠ 0 := by
      rw [h0_eq, h0_eq]; exact hfa.1.2.1
    have hcb0 : regTetCap0Pt (baryQ C0.faces[i].2.2) (ZQ C0.faces[i].2.2) 0 -
        regTetCap0Pt (baryQ C0.faces[i].2.1) (ZQ C0.faces[i].2.1) 0 ≠ 0 := by
      rw [h0_eq, h0_eq]; exact hfa.1.2.2
    have hab0 : regTetCap0Pt (baryQ C0.faces[i].1) (ZQ C0.faces[i].1) 0 -
        regTetCap0Pt (baryQ C0.faces[i].2.1) (ZQ C0.faces[i].2.1) 0 ≠ 0 := by
      intro h; apply hba0; rw [← neg_sub, h, neg_zero]
    have hac0 : regTetCap0Pt (baryQ C0.faces[i].1) (ZQ C0.faces[i].1) 0 -
        regTetCap0Pt (baryQ C0.faces[i].2.2) (ZQ C0.faces[i].2.2) 0 ≠ 0 := by
      intro h; apply hca0; rw [← neg_sub, h, neg_zero]
    have hbc0 : regTetCap0Pt (baryQ C0.faces[i].2.1) (ZQ C0.faces[i].2.1) 0 -
        regTetCap0Pt (baryQ C0.faces[i].2.2) (ZQ C0.faces[i].2.2) 0 ≠ 0 := by
      intro h; apply hcb0; rw [← neg_sub, h, neg_zero]
    obtain ⟨h1, hh1, ha1⟩ := angle_lt_open_at_zero ((hcont_cap0 _).sub (hcont_cap0 _))
      ((hcont_cap0 _).sub (hcont_cap0 _)) hba0 hca0 (by simpa [h0_eq] using hfa.2.1)
    obtain ⟨h2, hh2, ha2⟩ := angle_lt_open_at_zero ((hcont_cap0 _).sub (hcont_cap0 _))
      ((hcont_cap0 _).sub (hcont_cap0 _)) hab0 hcb0 (by simpa [h0_eq] using hfa.2.2.1)
    obtain ⟨h3', hh3, ha3⟩ := angle_lt_open_at_zero ((hcont_cap0 _).sub (hcont_cap0 _))
      ((hcont_cap0 _).sub (hcont_cap0 _)) hac0 hbc0 (by simpa [h0_eq] using hfa.2.2.2)
    refine ⟨min h1 (min h2 h3'), lt_min hh1 (lt_min hh2 hh3), fun h hh0 hh =>
      ⟨ha1 h hh0 (le_trans hh (min_le_left _ _)),
       ha2 h hh0 (le_trans hh (le_trans (min_le_right _ _) (min_le_left _ _))),
       ha3 h hh0 (le_trans hh (le_trans (min_le_right _ _) (min_le_right _ _)))⟩⟩
  have hne_f : (Finset.univ : Finset C0.FaceIdx).Nonempty := ⟨⟨0, C0.faces_nonempty⟩, Finset.mem_univ _⟩
  let h_ang : ℝ := Finset.univ.inf' hne_f fun i => (hcond_ang i).choose
  have h_ang_pos : 0 < h_ang := (Finset.lt_inf'_iff hne_f).mpr fun i _ => (hcond_ang i).choose_spec.1
  -- Wait: we can invoke `regTet_asymptotic_counterexample` directly? No, it hides `h`, UNLESS we
  -- pass a slightly strengthened `hcap0_noNet`? No, `hcap0_noNet` only restricts `s ≤ s₀`!
  -- Wait: EVEN BETTER! Notice that `regTet_asymptotic_counterexample` ONLY guarantees `h ≤ s₀ / √3`
  -- when `hcap0_noNet` has threshold `s₀`!
  -- SO IF WE SHRINK `s₀` TO `min s₀ (h_ang * √3)`... WAIT A SECOND!!
  -- `regTet_asymptotic_counterexample` STILL returns `∃ S, ...` without exposing `S = M.vertSet` at height `h`,
  -- so we cannot extract `MaxFaceAngleLT (faces S) θ` from its existential `S`!
  -- Therefore we replicate the short `IntMesh` selection here (with `h_bound` also bounded by `h_ang`)!
  let tris := canonTetTris C0
  let nV : ℕ := 4 + 4 * (C0.n - 3)
  let vmaps : Fin 4 → List ℕ := canonTetVmap C0.n
  let pts : ℝ → Fin nV → E3 := fun h j => regTetFamilyPt (by omega) baryQ ZQ h j.val
  have hm_pos : 0 < C0.n - 3 := by omega
  have htris_len : tris.length = 4 * C0.faces.length := by
    simp only [tris, canonTetTris, List.length_append, List.length_map]; ring
  have hvmap_lt : ∀ (k : Fin 4) (v : Fin C0.n), (vmaps k).getD v.val 0 < nV := by
    intro k v
    unfold vmaps canonTetVmap
    have hlen : (canonTetRim k).length = 3 := by fin_cases k <;> rfl
    by_cases hv : v.val < 3
    · rw [list_getD_eq_getElem _ _ (by simp [hlen]; omega), List.getElem_append_left (by omega)]
      have h4 : ∀ (k : Fin 4) (r : Fin 3), (canonTetRim k).getD r.val 0 < 4 := by decide
      have h := h4 k ⟨v.val, hv⟩
      rw [list_getD_eq_getElem _ _ (by omega)] at h
      dsimp only at h
      omega
    · rw [list_getD_eq_getElem _ _ (by simp [hlen]; omega), List.getElem_append_right (by omega)]
      simp only [hlen, List.getElem_map, List.getElem_range]
      have hk : k.val ≤ 3 := by omega
      have hvn := v.isLt
      have hmul : k.val * (C0.n - 3) ≤ 3 * (C0.n - 3) := Nat.mul_le_mul_right _ hk
      omega
  have hpts_vmap : ∀ (h : ℝ) (k : Fin 4) (v : Fin C0.n),
      regTetFamilyPt (by omega) baryQ ZQ h ((vmaps k).getD v.val 0) =
        tetIso k (regTetCap0Pt (baryQ v) (ZQ v) h) := by
    intro h k v
    have hlen : (canonTetRim k).length = 3 := by fin_cases k <;> rfl
    by_cases hv : v.val < 3
    · have hrim_eq : regTetCap0Pt (baryQ v) (ZQ v) h = regTetVertE3 ⟨v.val, by omega⟩ := by
        rcases v with ⟨vv, hvv⟩
        simp only at hv
        match vv with
        | 0 => rw [hbary_rim0, hZ_rim0]; simp [regTetCap0Pt, regTetBasePt]
        | 1 => rw [hbary_rim1, hZ_rim1]; simp [regTetCap0Pt, regTetBasePt]
        | 2 => rw [hbary_rim2, hZ_rim2]; simp [regTetCap0Pt, regTetBasePt]
        | _ + 3 => omega
      have hget : (vmaps k).getD v.val 0 = (canonTetRim k).getD v.val 0 := by
        unfold vmaps canonTetVmap
        rw [list_getD_eq_getElem _ _ (by simp [hlen]; omega), list_getD_eq_getElem _ _ (by omega),
          List.getElem_append_left (by omega)]
      have h4 : ∀ (k : Fin 4) (r : Fin 3), (canonTetRim k).getD r.val 0 < 4 := by decide
      have hlt4 := h4 k ⟨v.val, hv⟩
      rw [hrim_eq, hget]; unfold regTetFamilyPt; simp only [hlt4, ↓reduceDIte]
      exact (tetIso_regTetVertE3 k ⟨v.val, hv⟩).symm
    · have hget : (vmaps k).getD v.val 0 = 4 + k.val * (C0.n - 3) + (v.val - 3) := by
        unfold vmaps canonTetVmap
        rw [list_getD_eq_getElem _ _ (by simp [hlen]; omega), List.getElem_append_right (by omega)]
        simp [hlen]
      rw [hget]; unfold regTetFamilyPt
      have hnot4 : ¬ (4 + k.val * (C0.n - 3) + (v.val - 3) < 4) := by omega
      have hsub4 : 4 + k.val * (C0.n - 3) + (v.val - 3) - 4 = k.val * (C0.n - 3) + (v.val - 3) := by omega
      have hdiv : (k.val * (C0.n - 3) + (v.val - 3)) / (C0.n - 3) = k.val := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ hm_pos, Nat.div_eq_of_lt (by omega), Nat.zero_add]
      have hmod : (k.val * (C0.n - 3) + (v.val - 3)) % (C0.n - 3) = v.val - 3 := by
        rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
      simp only [hnot4, ↓reduceDIte, hm_pos, hsub4, hdiv, hmod, k.isLt]
      have hv_eq : (⟨3 + (v.val - 3), by omega⟩ : Fin C0.n) = v := Fin.ext (by dsimp; omega)
      rw [hv_eq]
  have hcont_pt : ∀ j : Fin nV, Continuous (fun h : ℝ => pts h j) := by
    intro j; dsimp only [pts]; unfold regTetFamilyPt; dsimp only
    split_ifs
    · exact continuous_const
    · exact (tetIso _).continuous.comp (hcont_cap0 _)
    · exact continuous_const
  have hcont_cross : ∀ {f1 f2 : ℝ → E3}, Continuous f1 → Continuous f2 →
      Continuous (fun h => crossR (f1 h) (f2 h)) := by
    intro f1 f2 hf1 hf2
    have hc : ∀ idx : Fin 3, Continuous (fun h => (crossR (f1 h) (f2 h)) idx) := by
      intro idx
      have hf1c : ∀ j : Fin 3, Continuous (fun h => f1 h j) := fun j => (PiLp.continuous_apply 2 _ j).comp hf1
      have hf2c : ∀ j : Fin 3, Continuous (fun h => f2 h j) := fun j => (PiLp.continuous_apply 2 _ j).comp hf2
      fin_cases idx
      · exact ((hf1c 1).mul (hf2c 2)).sub ((hf1c 2).mul (hf2c 1))
      · exact ((hf1c 2).mul (hf2c 0)).sub ((hf1c 0).mul (hf2c 2))
      · exact ((hf1c 0).mul (hf2c 1)).sub ((hf1c 1).mul (hf2c 0))
    exact (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi hc)
  have htet_comp : ∀ (k1 k2 : Fin 4) (x : E3),
      tetIso k1 (tetIso k2 x) = tetIso ⟨(k1.val ^^^ k2.val) % 4, Nat.mod_lt _ (by decide)⟩ x := by
    intro k1 k2 x; fin_cases k1 <;> fin_cases k2 <;> rw [E3_ext_iff] <;>
      refine ⟨?_, ?_, ?_⟩ <;> simp [tetIso, tetSignTuple, signFlipIso, signFlipE3]
  have htet_zero_apply : ∀ x : E3, tetIso 0 x = x := by
    intro x; rw [E3_ext_iff]; refine ⟨?_, ?_, ?_⟩ <;> simp [tetIso, tetSignTuple, signFlipIso, signFlipE3]
  have htet_perm_vert : ∀ (k : Fin 4) (r : Fin 4), ∃ r' : Fin 4, tetIso k (regTetVertE3 r) = regTetVertE3 r' := by
    intro k r
    refine ⟨⟨(k.val ^^^ r.val) % 4, Nat.mod_lt _ (by decide)⟩, ?_⟩
    fin_cases k <;> fin_cases r <;> rw [E3_ext_iff] <;>
      refine ⟨?_, ?_, ?_⟩ <;> simp [tetIso, tetSignTuple, signFlipIso, signFlipE3, regTetVertE3, regTetVertZ]
  have htet_sign : ∀ (k : Fin 4) (x : E3) (c : Fin 3), tetIso k x c = x c ∨ tetIso k x c = -(x c) := by
    intro k x c; fin_cases k <;> fin_cases c
    all_goals first
      | (left; simp [tetIso, tetSignTuple, signFlipIso, signFlipE3]; done)
      | (right; simp [tetIso, tetSignTuple, signFlipIso, signFlipE3]; done)
  -- Condition A: other-cap vertices strictly inside cap-0 faces for small `h > 0`.
  have hcond_other : ∀ (i : C0.FaceIdx) (j : Fin nV),
      (¬ ∃ q : Fin C0.n, (vmaps 0).getD q.val 0 = j.val) →
      ∃ h1 > 0, ∀ h : ℝ, 0 < h → h ≤ h1 →
        inner ℝ (crossR (regTetCap0Pt (baryQ C0.faces[i].2.1) (ZQ C0.faces[i].2.1) h -
                         regTetCap0Pt (baryQ C0.faces[i].1) (ZQ C0.faces[i].1) h)
                        (regTetCap0Pt (baryQ C0.faces[i].2.2) (ZQ C0.faces[i].2.2) h -
                         regTetCap0Pt (baryQ C0.faces[i].1) (ZQ C0.faces[i].1) h))
                (pts h j - regTetCap0Pt (baryQ C0.faces[i].1) (ZQ C0.faces[i].1) h) < 0 := by
    intro i j hj_not0
    let g : ℝ → ℝ := fun h =>
      inner ℝ (crossR (regTetCap0Pt (baryQ C0.faces[i].2.1) (ZQ C0.faces[i].2.1) h -
                       regTetCap0Pt (baryQ C0.faces[i].1) (ZQ C0.faces[i].1) h)
                      (regTetCap0Pt (baryQ C0.faces[i].2.2) (ZQ C0.faces[i].2.2) h -
                       regTetCap0Pt (baryQ C0.faces[i].1) (ZQ C0.faces[i].1) h))
              (pts h j - regTetCap0Pt (baryQ C0.faces[i].1) (ZQ C0.faces[i].1) h)
    have hg_cont : Continuous g :=
      (hcont_cross ((hcont_cap0 _).sub (hcont_cap0 _)) ((hcont_cap0 _).sub (hcont_cap0 _))).inner
        ((hcont_pt j).sub (hcont_cap0 _))
    have hg0 : g 0 < 0 := by
      dsimp only [g]
      rw [regTetCap0Pt_normal_zero _ _ _ _ _ _ (hbary_sum _) (hbary_sum _) (hbary_sum _),
        real_inner_smul_left, inner_sub_right]
      have hpa0 : regTetCap0Pt (baryQ C0.faces[i].1) (ZQ C0.faces[i].1) 0 =
          regTetBasePt (baryQ C0.faces[i].1) := by simp [regTetCap0Pt]
      rw [hpa0, inner_regTetN0_basePt _ (hbary_sum _)]
      have hdet_pos : (0 : ℝ) < 4 * (baryDet2 (baryQ C0.faces[i].1) (baryQ C0.faces[i].2.1)
          (baryQ C0.faces[i].2.2) : ℝ) := by have := hface_ccw i; positivity
      have hj_lt1 : inner ℝ regTetN0 (pts 0 j) < 1 := by
        dsimp only [pts]
        by_cases hj4 : j.val < 4
        · have hj3 : j.val = 3 := by
            by_contra hne3; apply hj_not0
            refine ⟨⟨j.val, by omega⟩, ?_⟩
            unfold vmaps canonTetVmap
            have h012 : ∀ r : ℕ, r < 3 → (canonTetRim 0 ++ (List.range (C0.n - 3)).map fun t => 4 + 0 * (C0.n - 3) + t).getD r 0 = r := by
              intro r hr
              rw [list_getD_eq_getElem _ _ (by simp [canonTetRim]; omega), List.getElem_append_left (by simp [canonTetRim]; omega)]
              match r with | 0 => rfl | 1 => rfl | 2 => rfl | _ + 3 => omega
            exact h012 j.val (by omega)
          unfold regTetFamilyPt; simp only [hj4, ↓reduceDIte]
          have hfin : (⟨j.val, hj4⟩ : Fin 4) = 3 := Fin.ext hj3
          rw [hfin, inner_regTetN0_tetV3]; norm_num
        · have hk_lt : (j.val - 4) / (C0.n - 3) < 4 := Nat.div_lt_of_lt_mul (by have := j.isLt; omega)
          have hk_ne0 : (⟨(j.val - 4) / (C0.n - 3), hk_lt⟩ : Fin 4) ≠ 0 := by
            intro hk0
            have hdiv0 : (j.val - 4) / (C0.n - 3) = 0 := congrArg Fin.val hk0
            have hlt_m : j.val - 4 < C0.n - 3 := by
              have hdm := Nat.div_add_mod (j.val - 4) (C0.n - 3)
              have hml := Nat.mod_lt (j.val - 4) hm_pos
              rw [hdiv0, mul_zero, zero_add] at hdm; omega
            apply hj_not0
            refine ⟨⟨3 + (j.val - 4), by omega⟩, ?_⟩
            unfold vmaps canonTetVmap
            rw [list_getD_eq_getElem _ _ (by simp [canonTetRim]; omega),
              List.getElem_append_right (by simp [canonTetRim])]
            simp [canonTetRim]; omega
          unfold regTetFamilyPt
          simp only [hj4, ↓reduceDIte, hm_pos, hk_lt, regTetCap0Pt, zero_mul, zero_smul, add_zero]
          have hint := hbary_int ⟨3 + (j.val - 4) % (C0.n - 3), by have := Nat.mod_lt (j.val - 4) hm_pos; omega⟩ (by simp)
          exact inner_regTetN0_otherCap _ hk_ne0 _ (hbary_sum _) hint.1 hint.2.1 hint.2.2.1
      exact mul_neg_of_pos_of_neg hdet_pos (by linarith)
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp (isOpen_lt hg_cont continuous_const) 0 hg0
    refine ⟨ε / 2, by positivity, fun h hh0 hh => hball ?_⟩
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hh0]; linarith
  -- Condition B: `q0 = 0` strictly inside cap-0 faces for small `h > 0`.
  have hcond_q0 : ∀ i : C0.FaceIdx,
      ∃ h1 > 0, ∀ h : ℝ, 0 < h → h ≤ h1 →
        inner ℝ (crossR (regTetCap0Pt (baryQ C0.faces[i].2.1) (ZQ C0.faces[i].2.1) h -
                         regTetCap0Pt (baryQ C0.faces[i].1) (ZQ C0.faces[i].1) h)
                        (regTetCap0Pt (baryQ C0.faces[i].2.2) (ZQ C0.faces[i].2.2) h -
                         regTetCap0Pt (baryQ C0.faces[i].1) (ZQ C0.faces[i].1) h))
                (0 - regTetCap0Pt (baryQ C0.faces[i].1) (ZQ C0.faces[i].1) h) < 0 := by
    intro i
    let g : ℝ → ℝ := fun h =>
      inner ℝ (crossR (regTetCap0Pt (baryQ C0.faces[i].2.1) (ZQ C0.faces[i].2.1) h -
                       regTetCap0Pt (baryQ C0.faces[i].1) (ZQ C0.faces[i].1) h)
                      (regTetCap0Pt (baryQ C0.faces[i].2.2) (ZQ C0.faces[i].2.2) h -
                       regTetCap0Pt (baryQ C0.faces[i].1) (ZQ C0.faces[i].1) h))
              (0 - regTetCap0Pt (baryQ C0.faces[i].1) (ZQ C0.faces[i].1) h)
    have hg_cont : Continuous g :=
      (hcont_cross ((hcont_cap0 _).sub (hcont_cap0 _)) ((hcont_cap0 _).sub (hcont_cap0 _))).inner
        (continuous_const.sub (hcont_cap0 _))
    have hg0 : g 0 < 0 := by
      dsimp only [g]
      rw [regTetCap0Pt_normal_zero _ _ _ _ _ _ (hbary_sum _) (hbary_sum _) (hbary_sum _),
        real_inner_smul_left, zero_sub, inner_neg_right]
      have hpa0 : regTetCap0Pt (baryQ C0.faces[i].1) (ZQ C0.faces[i].1) 0 =
          regTetBasePt (baryQ C0.faces[i].1) := by simp [regTetCap0Pt]
      rw [hpa0, inner_regTetN0_basePt _ (hbary_sum _)]
      have hdet_pos : (0 : ℝ) < 4 * (baryDet2 (baryQ C0.faces[i].1) (baryQ C0.faces[i].2.1)
          (baryQ C0.faces[i].2.2) : ℝ) := by have := hface_ccw i; positivity
      linarith
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp (isOpen_lt hg_cont continuous_const) 0 hg0
    refine ⟨ε / 2, by positivity, fun h hh0 hh => hball ?_⟩
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hh0]; linarith
  -- Condition C: pairwise distinct vertices at `h = 0` -> open around `0`!
  have hcond_dist : ∀ j1 j2 : Fin nV, j1 ≠ j2 →
      ∃ h1 > 0, ∀ h : ℝ, 0 < h → h ≤ h1 → pts h j1 ≠ pts h j2 := by
    intro j1 j2 hne
    have h0_ne : pts 0 j1 ≠ pts 0 j2 := by
      -- Exact same 3-way distinction via `inner (tetIso k regTetN0)`!
      have hchar_tet : ∀ (r : Fin 4) (k : Fin 4),
          inner ℝ (tetIso k regTetN0) (regTetVertE3 r) = if (r.val ∈ canonTetRim k) then 1 else -3 := by
        intro r k; fin_cases r <;> fin_cases k <;> rw [inner_E3] <;>
          simp [tetIso, tetSignTuple, signFlipIso, signFlipE3, regTetN0, regTetVertE3, regTetVertZ, canonTetRim] <;>
          norm_num
      have hchar_int : ∀ (k0 k : Fin 4) (v : Fin C0.n), 3 ≤ v.val →
          (k = k0 → inner ℝ (tetIso k regTetN0) (tetIso k0 (regTetBasePt (baryQ v))) = 1) ∧
          (k ≠ k0 → inner ℝ (tetIso k regTetN0) (tetIso k0 (regTetBasePt (baryQ v))) < 1) := by
        intro k0 k v hv
        constructor
        · rintro rfl; rw [tetIso_inner]; exact inner_regTetN0_basePt _ (hbary_sum v)
        · intro hne_k
          have hne_xor : (⟨(k.val ^^^ k0.val) % 4, Nat.mod_lt _ (by decide)⟩ : Fin 4) ≠ 0 := by
            fin_cases k <;> fin_cases k0 <;> simp_all
          have h1 : inner ℝ (tetIso k regTetN0) (tetIso k0 (regTetBasePt (baryQ v))) =
              inner ℝ regTetN0 (tetIso k (tetIso k0 (regTetBasePt (baryQ v)))) := by
            have hself : tetIso k (tetIso k regTetN0) = regTetN0 := (tetIso k).left_inv regTetN0
            calc _ = inner ℝ (tetIso k (tetIso k regTetN0)) (tetIso k (tetIso k0 (regTetBasePt (baryQ v)))) :=
                    (tetIso_inner k _ _).symm
              _ = _ := by rw [hself]
          rw [h1, htet_comp]
          have hint := hbary_int v hv
          exact inner_regTetN0_otherCap _ hne_xor _ (hbary_sum v) hint.1 hint.2.1 hint.2.2.1
      have hbase_inj : Function.Injective (fun v : Fin C0.n => regTetBasePt (baryQ v)) := by
        intro u v huv; apply hbary_inj
        have h0 := congrArg (fun x : E3 => x 0) huv
        have h1 := congrArg (fun x : E3 => x 1) huv
        have h2 := congrArg (fun x : E3 => x 2) huv
        simp only [regTetBasePt, regTetVertE3, regTetVertZ, PiLp.add_apply, PiLp.smul_apply,
          smul_eq_mul, toE3Raw_zero, toE3Raw_one, toE3Raw_two] at h0 h1 h2
        push_cast at h0 h1 h2
        exact Prod.ext (Rat.cast_injective (by linarith : ((baryQ u).1 : ℝ) = ((baryQ v).1 : ℝ)))
          (Prod.ext (Rat.cast_injective (by linarith : ((baryQ u).2.1 : ℝ) = ((baryQ v).2.1 : ℝ)))
                    (Rat.cast_injective (by linarith : ((baryQ u).2.2 : ℝ) = ((baryQ v).2.2 : ℝ))))
      intro heq; dsimp only [pts] at heq
      by_cases h1 : j1.val < 4 <;> by_cases h2 : j2.val < 4
      · unfold regTetFamilyPt at heq; simp only [h1, h2, ↓reduceDIte] at heq
        have htet_ne : ∀ r1 r2 : Fin 4, r1 ≠ r2 → regTetVertE3 r1 ≠ regTetVertE3 r2 := by
          intro r1 r2 hne_r hEq; fin_cases r1 <;> fin_cases r2
          all_goals first
            | exact absurd rfl hne_r
            | (have h0 := congrArg (fun x : E3 => x 0) hEq; have h1' := congrArg (fun x : E3 => x 1) hEq;
               have h2' := congrArg (fun x : E3 => x 2) hEq; simp [regTetVertE3, regTetVertZ] at h0 h1' h2'; linarith)
        exact htet_ne ⟨j1.val, h1⟩ ⟨j2.val, h2⟩ (fun h => hne (Fin.ext (by simpa using congrArg Fin.val h))) heq
      · have hk2 : (j2.val - 4) / (C0.n - 3) < 4 := Nat.div_lt_of_lt_mul (by have := j2.isLt; omega)
        unfold regTetFamilyPt at heq
        simp only [h1, h2, ↓reduceDIte, hm_pos, hk2, regTetCap0Pt, zero_mul, zero_smul, add_zero] at heq
        set k2 : Fin 4 := ⟨(j2.val - 4) / (C0.n - 3), hk2⟩
        set v2 : Fin C0.n := ⟨3 + (j2.val - 4) % (C0.n - 3), by have := Nat.mod_lt (j2.val - 4) hm_pos; omega⟩
        obtain ⟨k, hkk, hmem⟩ := regTet_exists_other_tetRim k2 ⟨j1.val, h1⟩
        have hL := hchar_tet ⟨j1.val, h1⟩ k; simp only [hmem, ↓reduceIte] at hL
        have hR := (hchar_int k2 k v2 (by simp [v2])).2 hkk
        rw [heq] at hL; linarith
      · have hk1 : (j1.val - 4) / (C0.n - 3) < 4 := Nat.div_lt_of_lt_mul (by have := j1.isLt; omega)
        unfold regTetFamilyPt at heq
        simp only [h1, h2, ↓reduceDIte, hm_pos, hk1, regTetCap0Pt, zero_mul, zero_smul, add_zero] at heq
        set k1 : Fin 4 := ⟨(j1.val - 4) / (C0.n - 3), hk1⟩
        set v1 : Fin C0.n := ⟨3 + (j1.val - 4) % (C0.n - 3), by have := Nat.mod_lt (j1.val - 4) hm_pos; omega⟩
        obtain ⟨k, hkk, hmem⟩ := regTet_exists_other_tetRim k1 ⟨j2.val, h2⟩
        have hL := hchar_tet ⟨j2.val, h2⟩ k; simp only [hmem, ↓reduceIte] at hL
        have hR := (hchar_int k1 k v1 (by simp [v1])).2 hkk
        rw [← heq] at hL; linarith
      · have hk1 : (j1.val - 4) / (C0.n - 3) < 4 := Nat.div_lt_of_lt_mul (by have := j1.isLt; omega)
        have hk2 : (j2.val - 4) / (C0.n - 3) < 4 := Nat.div_lt_of_lt_mul (by have := j2.isLt; omega)
        unfold regTetFamilyPt at heq
        simp only [h1, h2, ↓reduceDIte, hm_pos, hk1, hk2, regTetCap0Pt, zero_mul, zero_smul, add_zero] at heq
        set k1 : Fin 4 := ⟨(j1.val - 4) / (C0.n - 3), hk1⟩
        set k2 : Fin 4 := ⟨(j2.val - 4) / (C0.n - 3), hk2⟩
        set v1 : Fin C0.n := ⟨3 + (j1.val - 4) % (C0.n - 3), by have := Nat.mod_lt (j1.val - 4) hm_pos; omega⟩
        set v2 : Fin C0.n := ⟨3 + (j2.val - 4) % (C0.n - 3), by have := Nat.mod_lt (j2.val - 4) hm_pos; omega⟩
        by_cases hkeq : k1 = k2
        · rw [hkeq] at heq
          have hv_eq : v1 = v2 := hbase_inj ((tetIso k2).injective heq)
          have hmod_eq : (j1.val - 4) % (C0.n - 3) = (j2.val - 4) % (C0.n - 3) := by
            have := congrArg Fin.val hv_eq; dsimp only [v1, v2] at this; omega
          have hdiv_eq : (j1.val - 4) / (C0.n - 3) = (j2.val - 4) / (C0.n - 3) := congrArg Fin.val hkeq
          have h1e := Nat.div_add_mod (j1.val - 4) (C0.n - 3)
          have h2e := Nat.div_add_mod (j2.val - 4) (C0.n - 3)
          rw [hdiv_eq, hmod_eq] at h1e
          exact hne (Fin.ext (by omega))
        · have hL := (hchar_int k1 k1 v1 (by simp [v1])).1 rfl
          have hR := (hchar_int k2 k1 v2 (by simp [v2])).2 hkeq
          rw [heq] at hL; linarith
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp (isOpen_ne_fun (hcont_pt j1) (hcont_pt j2)) 0 h0_ne
    refine ⟨ε / 2, by positivity, fun h hh0 hh => hball ?_⟩
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hh0]; linarith
  -- Condition D: face-0 normals on caps 0, 1, 2 span `ℝ³` for small `h > 0`.
  have hcond_span : ∃ h1 > 0, ∀ h : ℝ, 0 < h → h ≤ h1 →
      let f0 := C0.faces[0]'C0.faces_nonempty
      let n0h := crossR (regTetCap0Pt (baryQ f0.2.1) (ZQ f0.2.1) h - regTetCap0Pt (baryQ f0.1) (ZQ f0.1) h)
                        (regTetCap0Pt (baryQ f0.2.2) (ZQ f0.2.2) h - regTetCap0Pt (baryQ f0.1) (ZQ f0.1) h)
      inner ℝ (crossR (tetIso 0 n0h) (tetIso 1 n0h)) (tetIso 2 n0h) ≠ 0 := by
    let f0 := C0.faces[0]'C0.faces_nonempty
    let n0f : ℝ → E3 := fun h =>
      crossR (regTetCap0Pt (baryQ f0.2.1) (ZQ f0.2.1) h - regTetCap0Pt (baryQ f0.1) (ZQ f0.1) h)
             (regTetCap0Pt (baryQ f0.2.2) (ZQ f0.2.2) h - regTetCap0Pt (baryQ f0.1) (ZQ f0.1) h)
    let g : ℝ → ℝ := fun h => inner ℝ (crossR (tetIso 0 (n0f h)) (tetIso 1 (n0f h))) (tetIso 2 (n0f h))
    have hn0f_cont : Continuous n0f :=
      hcont_cross ((hcont_cap0 _).sub (hcont_cap0 _)) ((hcont_cap0 _).sub (hcont_cap0 _))
    have hg_cont : Continuous g :=
      (hcont_cross ((tetIso 0).continuous.comp hn0f_cont) ((tetIso 1).continuous.comp hn0f_cont)).inner
        ((tetIso 2).continuous.comp hn0f_cont)
    have hg0 : g 0 ≠ 0 := by
      dsimp only [g, n0f]
      rw [regTetCap0Pt_normal_zero _ _ _ _ _ _ (hbary_sum _) (hbary_sum _) (hbary_sum _)]
      set c := 4 * (baryDet2 (baryQ f0.1) (baryQ f0.2.1) (baryQ f0.2.2) : ℝ)
      have hc_pos : 0 < c := by
        have hpos : (0 : ℝ) < (baryDet2 (baryQ f0.1) (baryQ f0.2.1) (baryQ f0.2.2) : ℝ) := by
          exact_mod_cast hface_ccw ⟨0, C0.faces_nonempty⟩
        positivity
      have hsmul : ∀ (k : Fin 4) (r : ℝ) (v : E3), tetIso k (r • v) = r • tetIso k v := by
        intro k r v; fin_cases k <;> rw [E3_ext_iff] <;> refine ⟨?_, ?_, ?_⟩ <;>
          simp [tetIso, tetSignTuple, signFlipIso, signFlipE3]
      rw [hsmul, hsmul, hsmul, crossR_smul_left, crossR_smul_right, smul_smul,
        real_inner_smul_left, real_inner_smul_right]
      exact mul_ne_zero (mul_ne_zero hc_pos.ne' hc_pos.ne') (mul_ne_zero hc_pos.ne' det_regTetNormals)
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp (isOpen_ne_fun hg_cont continuous_const) 0 hg0
    refine ⟨ε / 2, by positivity, fun h hh0 hh => hball ?_⟩
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hh0]; linarith
  -- Take rational `hq > 0` below ALL thresholds (including `h_ang`!)
  obtain ⟨s₀, hs₀_pos, hcap0_no⟩ := hcap0_noNet
  obtain ⟨h_sp, h_sp_pos, hsp_ok⟩ := hcond_span
  let h_q0 : ℝ := Finset.univ.inf' hne_f fun i => (hcond_q0 i).choose
  have h_q0_pos : 0 < h_q0 := (Finset.lt_inf'_iff hne_f).mpr fun i _ => (hcond_q0 i).choose_spec.1
  let h_oth_fn : C0.FaceIdx × Fin nV → ℝ := fun p =>
    if h : ¬ ∃ q : Fin C0.n, (vmaps 0).getD q.val 0 = p.2.val then (hcond_other p.1 p.2 h).choose else 1
  have hne_fv : (Finset.univ : Finset (C0.FaceIdx × Fin nV)).Nonempty :=
    ⟨(⟨0, C0.faces_nonempty⟩, ⟨0, by omega⟩), Finset.mem_univ _⟩
  let h_oth : ℝ := Finset.univ.inf' hne_fv h_oth_fn
  have h_oth_pos : 0 < h_oth := (Finset.lt_inf'_iff hne_fv).mpr fun p _ => by
    dsimp only [h_oth_fn]
    by_cases h : ¬ ∃ q : Fin C0.n, (vmaps 0).getD q.val 0 = p.2.val
    · rw [dif_pos h]; exact (hcond_other p.1 p.2 h).choose_spec.1
    · rw [dif_neg h]; exact one_pos
  let h_dst_fn : Fin nV × Fin nV → ℝ := fun p =>
    if h : p.1 ≠ p.2 then (hcond_dist p.1 p.2 h).choose else 1
  have hne_vv : (Finset.univ : Finset (Fin nV × Fin nV)).Nonempty :=
    ⟨(⟨0, by omega⟩, ⟨0, by omega⟩), Finset.mem_univ _⟩
  let h_dst : ℝ := Finset.univ.inf' hne_vv h_dst_fn
  have h_dst_pos : 0 < h_dst := (Finset.lt_inf'_iff hne_vv).mpr fun p _ => by
    dsimp only [h_dst_fn]
    by_cases h : p.1 ≠ p.2
    · rw [dif_pos h]; exact (hcond_dist p.1 p.2 h).choose_spec.1
    · rw [dif_neg h]; exact one_pos
  set h_bound := min h_ang (min (s₀ / Real.sqrt 3) (min h_sp (min h_q0 (min h_oth h_dst))))
  have hh_bound_pos : 0 < h_bound := by
    have hsqrt3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    exact lt_min h_ang_pos (lt_min (div_pos hs₀_pos hsqrt3) (lt_min h_sp_pos (lt_min h_q0_pos (lt_min h_oth_pos h_dst_pos))))
  obtain ⟨hq, hq_pos, hq_lt⟩ := exists_rat_btwn hh_bound_pos
  set h : ℝ := (hq : ℝ)
  have hh_pos : 0 < h := hq_pos
  have hh_le_ang : h ≤ h_ang := le_trans hq_lt.le (min_le_left _ _)
  have hh_le_rest : h ≤ min (s₀ / Real.sqrt 3) (min h_sp (min h_q0 (min h_oth h_dst))) :=
    le_trans hq_lt.le (min_le_right _ _)
  have hh_le_s0 : h * Real.sqrt 3 ≤ s₀ :=
    (le_div_iff₀ (Real.sqrt_pos.mpr (by norm_num))).mp (le_trans hh_le_rest (min_le_left _ _))
  have hh_le_sp : h ≤ h_sp := le_trans hh_le_rest (le_trans (min_le_right _ _) (min_le_left _ _))
  have hh_le_q0 : h ≤ h_q0 := le_trans hh_le_rest (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _)))
  have hh_le_oth : h ≤ h_oth := le_trans hh_le_rest (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))))
  have hh_le_dst : h ≤ h_dst := le_trans hh_le_rest (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _))))
  -- Build exact `IntMesh M` at rational height `hq`!
  have hrat_pts : ∀ j : Fin nV, ∀ c : Fin 3, ∃ q : ℚ, pts h j c = (q : ℝ) := by
    have hrat_cap0 : ∀ (v : Fin C0.n) (c : Fin 3), ∃ q : ℚ, regTetCap0Pt (baryQ v) (ZQ v) h c = (q : ℝ) := by
      intro v c; fin_cases c
      · refine ⟨(baryQ v).1 + (baryQ v).2.1 - (baryQ v).2.2 + hq * ZQ v, ?_⟩
        change regTetCap0Pt (baryQ v) (ZQ v) h 0 = _
        simp only [regTetCap0Pt, regTetBasePt, regTetVertE3, regTetVertZ, regTetN0,
          PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, toE3Raw_zero]; push_cast; ring
      · refine ⟨(baryQ v).1 - (baryQ v).2.1 + (baryQ v).2.2 + hq * ZQ v, ?_⟩
        change regTetCap0Pt (baryQ v) (ZQ v) h 1 = _
        simp only [regTetCap0Pt, regTetBasePt, regTetVertE3, regTetVertZ, regTetN0,
          PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, toE3Raw_one]; push_cast; ring
      · refine ⟨(baryQ v).1 - (baryQ v).2.1 - (baryQ v).2.2 - hq * ZQ v, ?_⟩
        change regTetCap0Pt (baryQ v) (ZQ v) h 2 = _
        simp only [regTetCap0Pt, regTetBasePt, regTetVertE3, regTetVertZ, regTetN0,
          PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, toE3Raw_two]; push_cast; ring
    intro j c; dsimp only [pts]; unfold regTetFamilyPt
    by_cases h4 : j.val < 4
    · simp only [h4, ↓reduceDIte]
      fin_cases c
      · exact ⟨(regTetVertZ ⟨j.val, h4⟩).1, by change regTetVertE3 _ 0 = _; simp [regTetVertE3]⟩
      · exact ⟨(regTetVertZ ⟨j.val, h4⟩).2.1, by change regTetVertE3 _ 1 = _; simp [regTetVertE3]⟩
      · exact ⟨(regTetVertZ ⟨j.val, h4⟩).2.2, by change regTetVertE3 _ 2 = _; simp [regTetVertE3]⟩
    · have hk : (j.val - 4) / (C0.n - 3) < 4 := Nat.div_lt_of_lt_mul (by have := j.isLt; omega)
      simp only [h4, ↓reduceDIte, hm_pos, hk]
      obtain ⟨q, hqc⟩ := hrat_cap0 _ c
      rcases htet_sign ⟨(j.val - 4) / (C0.n - 3), hk⟩ _ c with hs | hs
      · exact ⟨q, hs.trans hqc⟩
      · exact ⟨-q, by rw [hs, hqc, Rat.cast_neg]⟩
  -- Build `IntMesh` from rational points `pts h`!
  let qpt : Fin nV → ℚ × ℚ × ℚ := fun i => ((hrat_pts i 0).choose, (hrat_pts i 1).choose, (hrat_pts i 2).choose)
  have hqpt : ∀ i : Fin nV, pts h i 0 = ((qpt i).1 : ℝ) ∧ pts h i 1 = ((qpt i).2.1 : ℝ) ∧ pts h i 2 = ((qpt i).2.2 : ℝ) :=
    fun i => ⟨(hrat_pts i 0).choose_spec, (hrat_pts i 1).choose_spec, (hrat_pts i 2).choose_spec⟩
  let D : ℕ := ∏ i : Fin nV, ((qpt i).1.den * (qpt i).2.1.den * (qpt i).2.2.den)
  have hD_pos : 0 < D := Finset.prod_pos fun i _ => Nat.mul_pos (Nat.mul_pos (qpt i).1.pos (qpt i).2.1.pos) (qpt i).2.2.pos
  have hdvd : ∀ i : Fin nV, (qpt i).1.den ∣ D ∧ (qpt i).2.1.den ∣ D ∧ (qpt i).2.2.den ∣ D := fun i => by
    have hprod : (qpt i).1.den * (qpt i).2.1.den * (qpt i).2.2.den ∣ D := Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
    exact ⟨dvd_trans (dvd_trans (dvd_mul_right _ _) (dvd_mul_right _ _)) hprod,
           dvd_trans (dvd_trans (dvd_mul_left _ _) (dvd_mul_right _ _)) hprod,
           dvd_trans (dvd_mul_left _ _) hprod⟩
  let toZ (q : ℚ) : ℤ := q.num * Int.ofNat (D / q.den)
  have htoZ : ∀ (q : ℚ), q.den ∣ D → ((D : ℝ)⁻¹ * (toZ q : ℝ)) = (q : ℝ) := fun q hdiv => by
    have hDR : (D : ℝ) ≠ 0 := (Nat.cast_pos.mpr hD_pos).ne'
    have hqR : (q.den : ℝ) ≠ 0 := (Nat.cast_pos.mpr q.pos).ne'
    have hmulR : ((D / q.den : ℕ) : ℝ) * (q.den : ℝ) = (D : ℝ) := by exact_mod_cast Nat.div_mul_cancel hdiv
    rw [Rat.cast_def]; dsimp only [toZ]; push_cast
    rw [inv_mul_eq_div, div_eq_div_iff hDR hqR]
    calc (q.num : ℝ) * ((D / q.den : ℕ) : ℝ) * (q.den : ℝ)
        = (q.num : ℝ) * (((D / q.den : ℕ) : ℝ) * (q.den : ℝ)) := by ring
      _ = (q.num : ℝ) * (D : ℝ) := by rw [hmulR]
  let verts : List Vec3Z := (List.finRange nV).map fun i => (toZ (qpt i).1, toZ (qpt i).2.1, toZ (qpt i).2.2)
  let M : IntMesh := ⟨D, hD_pos, verts, (0, 0, 0), tris⟩
  have hM_len : M.verts.length = nV := by simp [M, verts]
  have hM_pt : ∀ i : Fin nV, M.pt i.val = pts h i := fun i => by
    have hptZ : verts.getD i.val (0, 0, 0) = (toZ (qpt i).1, toZ (qpt i).2.1, toZ (qpt i).2.2) := by
      rw [list_getD_eq_getElem _ _ (by simp [verts])]; simp [verts]
    rw [E3_ext_iff]; unfold IntMesh.pt IntMesh.toE3 IntMesh.ptZ
    change ((D : ℝ)⁻¹ • toE3Raw (verts.getD i.val (0, 0, 0))) 0 = _ ∧
           ((D : ℝ)⁻¹ • toE3Raw (verts.getD i.val (0, 0, 0))) 1 = _ ∧
           ((D : ℝ)⁻¹ • toE3Raw (verts.getD i.val (0, 0, 0))) 2 = _
    simp only [hptZ, PiLp.smul_apply, smul_eq_mul, toE3Raw_zero, toE3Raw_one, toE3Raw_two]
    exact ⟨(htoZ _ (hdvd i).1).trans (hqpt i).1.symm,
           (htoZ _ (hdvd i).2.1).trans (hqpt i).2.1.symm,
           (htoZ _ (hdvd i).2.2).trans (hqpt i).2.2.symm⟩
  have hM_pt_eq : ∀ idx : ℕ, idx < nV → M.pt idx = regTetFamilyPt (by omega) baryQ ZQ h idx := fun idx hidx =>
    hM_pt ⟨idx, hidx⟩
  have hM_verts_nodup : M.verts.Nodup := by
    rw [List.nodup_iff_injective_getElem]
    intro ⟨a, ha⟩ ⟨b, hb⟩ hab; apply Fin.ext; dsimp only; by_contra hne
    dsimp only at hab
    have hpt_eq : M.pt a = M.pt b := by
      unfold IntMesh.pt IntMesh.ptZ; rw [list_getD_eq_getElem _ _ ha, list_getD_eq_getElem _ _ hb, hab]
    have ha' : a < nV := by omega
    have hb' : b < nV := by omega
    rw [hM_pt ⟨a, ha'⟩, hM_pt ⟨b, hb'⟩] at hpt_eq
    have hfin_ne : (⟨a, ha'⟩ : Fin nV) ≠ ⟨b, hb'⟩ := fun e => hne (by simpa using congrArg Fin.val e)
    have hle_p : h ≤ (hcond_dist ⟨a, ha'⟩ ⟨b, hb'⟩ hfin_ne).choose := by
      have h1 := Finset.inf'_le h_dst_fn (Finset.mem_univ ((⟨a, ha'⟩, ⟨b, hb'⟩) : Fin nV × Fin nV))
      change h_dst ≤ if h : (⟨a, ha'⟩ : Fin nV) ≠ ⟨b, hb'⟩ then (hcond_dist ⟨a, ha'⟩ ⟨b, hb'⟩ h).choose else 1 at h1
      rw [dif_pos hfin_ne] at h1; exact le_trans hh_le_dst h1
    exact (hcond_dist ⟨a, ha'⟩ ⟨b, hb'⟩ hfin_ne).choose_spec.2 h hh_pos hle_p hpt_eq
  have hM_dist : M.checkVertsDistinct = true := isStrictlySorted_msort_vec3Z_of_nodup M.verts hM_verts_nodup
  have hM_tval : M.checkTrisValid = true := by unfold IntMesh.checkTrisValid; rw [hM_len]; exact htrisValid
  have hM_mani : M.checkClosedManifold = true := hclosed
  have hM_mdeg3 : checkMinDegree M.verts.length M.tris 3 = true := by
    rw [hM_len]; unfold checkMinDegree at hminDeg ⊢
    have hmono : ∀ (rem cur : ℕ) (l : List ℕ), checkSortedRunsGE d cur rem l = true → checkSortedRunsGE 3 cur rem l = true := by
      intro rem; induction rem with
      | zero => intro _ _ _; rfl
      | succ rem ih =>
        intro cur l hl; unfold checkSortedRunsGE at hl ⊢
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hl ⊢
        exact ⟨by omega, ih (cur + 1) _ hl.2⟩
    exact hmono _ _ _ hminDeg
  have htetIso_perm : ∀ (k : Fin 4) (j : Fin nV), ∃ j' : Fin nV, tetIso k (pts h j) = pts h j' := by
    intro k j; dsimp only [pts]
    by_cases hj4 : j.val < 4
    · unfold regTetFamilyPt; simp only [hj4, ↓reduceDIte]
      obtain ⟨r', hr'⟩ := htet_perm_vert k ⟨j.val, hj4⟩
      exact ⟨⟨r'.val, by omega⟩, by simp only [r'.isLt, ↓reduceDIte]; exact hr'⟩
    · have hk_lt : (j.val - 4) / (C0.n - 3) < 4 := Nat.div_lt_of_lt_mul (by have := j.isLt; omega)
      set k0 : Fin 4 := ⟨(j.val - 4) / (C0.n - 3), hk_lt⟩
      set r := (j.val - 4) % (C0.n - 3)
      have hr_lt : r < C0.n - 3 := Nat.mod_lt _ hm_pos
      set k' : Fin 4 := ⟨(k.val ^^^ k0.val) % 4, Nat.mod_lt _ (by decide)⟩
      have hidx_lt : 4 + k'.val * (C0.n - 3) + r < nV := by have := k'.isLt; dsimp only [nV]; nlinarith
      refine ⟨⟨4 + k'.val * (C0.n - 3) + r, hidx_lt⟩, ?_⟩
      unfold regTetFamilyPt
      have hnot4' : ¬ (4 + k'.val * (C0.n - 3) + r < 4) := by omega
      have hsub4' : 4 + k'.val * (C0.n - 3) + r - 4 = k'.val * (C0.n - 3) + r := by omega
      have hdiv' : (k'.val * (C0.n - 3) + r) / (C0.n - 3) = k'.val := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ hm_pos, Nat.div_eq_of_lt hr_lt, Nat.zero_add]
      have hmod' : (k'.val * (C0.n - 3) + r) % (C0.n - 3) = r := by
        rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr_lt]
      simp only [hj4, hnot4', ↓reduceDIte, hm_pos, hk_lt, hsub4', hdiv', hmod', k'.isLt]
      exact htet_comp k k0 _
  have hmem_tris : ∀ t ∈ M.tris, ∃ (k : Fin 4) (i : C0.FaceIdx), t = mapCapFace (vmaps k) C0.faces[i] := by
    intro t ht
    simp only [M, tris, canonTetTris, List.mem_append, List.mem_map] at ht
    rcases ht with ((⟨f, hf, rfl⟩ | ⟨f, hf, rfl⟩) | ⟨f, hf, rfl⟩) | ⟨f, hf, rfl⟩
    · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hf; exact ⟨0, ⟨i, hi⟩, rfl⟩
    · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hf; exact ⟨1, ⟨i, hi⟩, rfl⟩
    · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hf; exact ⟨2, ⟨i, hi⟩, rfl⟩
    · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hf; exact ⟨3, ⟨i, hi⟩, rfl⟩
  let cap0Normal : C0.FaceIdx → E3 := fun i =>
    crossR (regTetCap0Pt (baryQ C0.faces[i].2.1) (ZQ C0.faces[i].2.1) h -
            regTetCap0Pt (baryQ C0.faces[i].1) (ZQ C0.faces[i].1) h)
           (regTetCap0Pt (baryQ C0.faces[i].2.2) (ZQ C0.faces[i].2.2) h -
            regTetCap0Pt (baryQ C0.faces[i].1) (ZQ C0.faces[i].1) h)
  have hM_normal_cap : ∀ (k : Fin 4) (i : C0.FaceIdx),
      M.realNormal (mapCapFace (vmaps k) C0.faces[i]) = tetIso k (cap0Normal i) := fun k i => by
    unfold IntMesh.realNormal mapCapFace
    rw [hM_pt_eq _ (hvmap_lt k C0.faces[i].1), hM_pt_eq _ (hvmap_lt k C0.faces[i].2.1),
      hM_pt_eq _ (hvmap_lt k C0.faces[i].2.2), hpts_vmap, hpts_vmap, hpts_vmap,
      ← tetIso_sub, ← tetIso_sub, tetIso_crossR]
  have hM_q0_in : M.checkQ0Inside = true := by
    unfold IntMesh.checkQ0Inside; rw [List.all_eq_true]; intro t ht
    simp only [BitTree.getD_ofList, decide_eq_true_eq]
    change dotZ (M.faceNormal t) (subZ M.q0 (M.ptZ t.1)) < 0
    rw [← M.inner_realNormal_lt_iff t M.q0]
    obtain ⟨k, i, rfl⟩ := hmem_tris t ht
    have hq0_zero : M.toE3 M.q0 = 0 := by unfold IntMesh.toE3; rw [E3_ext_iff]; simp [M]
    have ht1 : M.pt (mapCapFace (vmaps k) C0.faces[i]).1 =
        tetIso k (regTetCap0Pt (baryQ C0.faces[i].1) (ZQ C0.faces[i].1) h) := by
      unfold mapCapFace; rw [hM_pt_eq _ (hvmap_lt k _), hpts_vmap]
    unfold IntMesh.realOffset
    rw [hM_normal_cap k i, ht1, hq0_zero, ← sub_lt_zero, ← inner_sub_right, ← tetIso_zero k,
      ← tetIso_sub, tetIso_inner]
    exact (hcond_q0 i).choose_spec.2 h hh_pos (le_trans hh_le_q0 (Finset.inf'_le _ (Finset.mem_univ i)))
  have hM_span : M.checkNormalsSpan3 = true := by
    let fi0 : C0.FaceIdx := ⟨0, C0.faces_nonempty⟩
    let f0 := mapCapFace (vmaps 0) C0.faces[fi0]
    let g1 := mapCapFace (vmaps 1) C0.faces[fi0]
    let g2 := mapCapFace (vmaps 2) C0.faces[fi0]
    have hdet3 : inner ℝ (crossR (M.realNormal f0) (M.realNormal g1)) (M.realNormal g2) ≠ 0 := by
      rw [hM_normal_cap 0 fi0, hM_normal_cap 1 fi0, hM_normal_cap 2 fi0]; exact hsp_ok h hh_pos hh_le_sp
    have htris_cons : ∃ rest : List (ℕ × ℕ × ℕ), M.tris = f0 :: rest ∧ g1 ∈ rest ∧ g2 ∈ rest := by
      cases hc : C0.faces with
      | nil => have := C0.faces_nonempty; rw [hc] at this; simp at this
      | cons hd tl =>
        have hf0_eq : f0 = mapCapFace (vmaps 0) hd := by simp [f0, fi0, hc]
        have hg1_eq : g1 = mapCapFace (vmaps 1) hd := by simp [g1, fi0, hc]
        have hg2_eq : g2 = mapCapFace (vmaps 2) hd := by simp [g2, fi0, hc]
        refine ⟨tl.map (mapCapFace (vmaps 0)) ++ (hd :: tl).map (mapCapFace (vmaps 1)) ++
          (hd :: tl).map (mapCapFace (vmaps 2)) ++ (hd :: tl).map (mapCapFace (vmaps 3)), ?_, ?_, ?_⟩
        · dsimp only [M, tris, canonTetTris]; rw [hc]; simp only [List.map_cons, List.cons_append, hf0_eq, vmaps]
        · simp [hg1_eq]
        · simp [hg2_eq]
    obtain ⟨rest, hM_cons, hg1_mem, hg2_mem⟩ := htris_cons
    exact regTet_checkNormalsSpan3_aux M f0 g1 g2 rest hM_cons hg1_mem hg2_mem hdet3
  have hM_struct : M.checkStructure = true := by
    unfold IntMesh.checkStructure; simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨⟨⟨⟨⟨by omega, hM_dist⟩, hM_tval⟩, hM_q0_in⟩, hM_mani⟩, hM_mdeg3⟩, hM_span⟩
  have hM_conv : ∀ t ∈ M.tris, checkFaceConvexAt M.verts (M.ptZ t.1) (M.ptZ t.2.1) (M.ptZ t.2.2) = true := by
    intro t ht; obtain ⟨k, i, rfl⟩ := hmem_tris t ht
    unfold checkFaceConvexAt; rw [List.all_eq_true]; intro p hp
    obtain ⟨j, hj_lt, rfl⟩ := List.mem_iff_getElem.mp hp
    have hj_nV : j < nV := by omega
    have hptZ_j : M.verts[j]'hj_lt = M.ptZ j := by unfold IntMesh.ptZ; rw [list_getD_eq_getElem _ _ hj_lt]
    rw [hptZ_j]; set t0 := mapCapFace (vmaps k) C0.faces[i]
    by_cases hmem_t : M.ptZ j = M.ptZ t0.1 ∨ M.ptZ j = M.ptZ t0.2.1 ∨ M.ptZ j = M.ptZ t0.2.2
    · simp only [Bool.or_eq_true, beq_iff_eq]
      rcases hmem_t with h1 | h2 | h3
      · exact Or.inl (Or.inl (Or.inl h1))
      · exact Or.inl (Or.inl (Or.inr h2))
      · exact Or.inl (Or.inr h3)
    · push Not at hmem_t; simp only [Bool.or_eq_true, decide_eq_true_eq]; right
      change dotZ (M.faceNormal t0) (subZ (M.ptZ j) (M.ptZ t0.1)) < 0
      rw [← M.inner_realNormal_lt_iff t0 (M.ptZ j)]
      change inner ℝ (M.realNormal t0) (M.pt j) < inner ℝ (M.realNormal t0) (M.pt t0.1)
      rw [← sub_lt_zero, ← inner_sub_right, hM_normal_cap k i]
      have ht1 : M.pt t0.1 = tetIso k (regTetCap0Pt (baryQ C0.faces[i].1) (ZQ C0.faces[i].1) h) := by
        dsimp only [t0, mapCapFace]; rw [hM_pt_eq _ (hvmap_lt k _), hpts_vmap]
      obtain ⟨j', hj'⟩ := htetIso_perm k ⟨j, hj_nV⟩
      have hMj : M.pt j = tetIso k (pts h j') := by
        have hinv : tetIso k (tetIso k (pts h ⟨j, hj_nV⟩)) = pts h ⟨j, hj_nV⟩ := by
          rw [htet_comp]
          have h0 : (⟨(k.val ^^^ k.val) % 4, Nat.mod_lt _ (by decide)⟩ : Fin 4) = 0 := by fin_cases k <;> decide
          rw [h0, htet_zero_apply]
        rw [hM_pt ⟨j, hj_nV⟩, ← hinv, hj']
      rw [ht1, hMj, ← tetIso_sub, tetIso_inner]
      by_cases hcap0_mem : ∃ q : Fin C0.n, (vmaps 0).getD q.val 0 = j'.val
      · obtain ⟨q, hq_eq⟩ := hcap0_mem
        have hq_pt : pts h j' = regTetCap0Pt (baryQ q) (ZQ q) h := by
          dsimp only [pts]; rw [← hq_eq, hpts_vmap, htet_zero_apply]
        have hq_ne : q ≠ C0.faces[i].1 ∧ q ≠ C0.faces[i].2.1 ∧ q ≠ C0.faces[i].2.2 := by
          have hne_pt : ∀ v : Fin C0.n, M.pt j ≠ tetIso k (regTetCap0Pt (baryQ v) (ZQ v) h) → q ≠ v := by
            intro v hv heq; subst heq; apply hv; rw [hMj, hq_pt]
          refine ⟨hne_pt _ ?_, hne_pt _ ?_, hne_pt _ ?_⟩
          · intro hEq; apply hmem_t.1; apply M.toE3_injective; change M.pt j = M.pt t0.1; rw [hEq, ht1]
          · intro hEq; apply hmem_t.2.1; apply M.toE3_injective; change M.pt j = M.pt t0.2.1
            have ht2 : M.pt t0.2.1 = tetIso k (regTetCap0Pt (baryQ C0.faces[i].2.1) (ZQ C0.faces[i].2.1) h) := by
              dsimp only [t0, mapCapFace]; rw [hM_pt_eq _ (hvmap_lt k _), hpts_vmap]
            rw [hEq, ht2]
          · intro hEq; apply hmem_t.2.2; apply M.toE3_injective; change M.pt j = M.pt t0.2.2
            have ht3 : M.pt t0.2.2 = tetIso k (regTetCap0Pt (baryQ C0.faces[i].2.2) (ZQ C0.faces[i].2.2) h) := by
              dsimp only [t0, mapCapFace]; rw [hM_pt_eq _ (hvmap_lt k _), hpts_vmap]
            rw [hEq, ht3]
        rw [hq_pt]; dsimp only [cap0Normal]
        rw [regTetCap0Pt_sameCap_det _ _ _ _ _ _ _ _ h (hbary_sum _) (hbary_sum _) (hbary_sum _) (hbary_sum _)]
        have hdet3_neg : (baryDet3 (baryQ C0.faces[i].1) (ZQ C0.faces[i].1)
            (baryQ C0.faces[i].2.1) (ZQ C0.faces[i].2.1)
            (baryQ C0.faces[i].2.2) (ZQ C0.faces[i].2.2) (baryQ q) (ZQ q) : ℝ) < 0 := by
          exact_mod_cast hconcave i q hq_ne.1 hq_ne.2.1 hq_ne.2.2
        exact mul_neg_of_pos_of_neg (by positivity) hdet3_neg
      · have hle_p : h ≤ (hcond_other i j' hcap0_mem).choose := by
          have h1 := Finset.inf'_le h_oth_fn (Finset.mem_univ (i, j'))
          change h_oth ≤ if h : ¬ ∃ q : Fin C0.n, (vmaps 0).getD q.val 0 = j'.val then (hcond_other i j' h).choose else 1 at h1
          rw [dif_pos hcap0_mem] at h1; exact le_trans hh_le_oth h1
        exact (hcond_other i j' hcap0_mem).choose_spec.2 h hh_pos hle_p
  have hM_4cap : checkFourCapTet M C0 vmaps = true := by
    have hss : ∀ l : List (ℕ × ℕ × ℕ), checkStrictlySortedTris l = isStrictlySorted ltTriNat l := by
      intro l; induction l with
      | nil => rfl
      | cons a tl ih => cases tl with | nil => rfl | cons b rest => simp only [checkStrictlySortedTris, isStrictlySorted, ih]
    unfold checkFourCapTet; unfold checkFourCapPartitionTris checkTrisSameSet at hpart4
    simp only [Bool.and_eq_true, BitTree.getD_ofList] at hpart4 ⊢
    refine ⟨⟨⟨?_, hpart4.1.1.2⟩, by rw [hss]; exact hpart4.1.2⟩, hpart4.2⟩
    rw [List.all_eq_true]; intro k hk
    have hlen_k : (vmaps k).length = C0.n := beq_iff_eq.mp (List.all_eq_true.mp hpart4.1.1.1 k hk)
    simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range, decide_eq_true_eq]
    refine ⟨⟨hlen_k, fun idx hidx => ?_⟩, fun v hv => ?_⟩
    · obtain ⟨vi, hvi, rfl⟩ := List.mem_iff_getElem.mp hidx
      rw [hM_len]; have hlt := hvmap_lt k ⟨vi, by omega⟩; rwa [list_getD_eq_getElem _ _ hvi] at hlt
    · apply M.toE3_injective
      change M.toE3 (tetIsoZ k (M.ptZ ((vmaps 0).getD v 0))) = M.pt ((vmaps k).getD v 0)
      rw [← tetIso_toE3]; change tetIso k (M.pt ((vmaps 0).getD v 0)) = M.pt ((vmaps k).getD v 0)
      rw [hM_pt_eq _ (hvmap_lt 0 ⟨v, hv⟩), hM_pt_eq _ (hvmap_lt k ⟨v, hv⟩), hpts_vmap, hpts_vmap, htet_zero_apply]
  -- Prove `MaxFaceAngleLT (faces M.vertSet) θ` from `hcond_ang` + `tetIso_angle`!
  have hM_maxAng : MaxFaceAngleLT (faces M.vertSet) θ :=
    regTet_maxFaceAngleLT_aux M C0 baryQ ZQ vmaps h θ hM_struct hM_conv hmem_tris
      (fun k v => by rw [hM_pt_eq _ (hvmap_lt k v), hpts_vmap])
      (fun i => (hcond_ang i).choose_spec.2 h hh_pos (le_trans hh_le_ang (Finset.inf'_le _ (Finset.mem_univ i))))
  refine ⟨M.vertSet, ?_, M.isRationalPolytope_vertSet,
    M.isTriangulatedPolytope_of_checks hM_struct hM_conv, ?_,
    M.minVertexDegreeGE_of_check d hM_struct hM_conv (by rw [hM_len]; exact hminDeg),
    hM_maxAng, ?_⟩
  · rw [M.vertSet_card_of_distinct hM_dist, hM_len]
  · rw [M.faces_card_of_checks hM_struct hM_conv, htris_len]
  · apply regtet_hasNoNet_of_cap0 M C0 vmaps dualTree hM_struct hM_conv hdualTree hM_4cap
    have hpts0_eq : (fun v : Fin C0.n => M.pt ((vmaps 0).getD v.val 0)) =
        (fun v : Fin C0.n => regTetCap0Pt (baryQ v) (ZQ v) ((h * Real.sqrt 3) / Real.sqrt 3)) := by
      funext v
      have hsqrt3 : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
      rw [mul_div_cancel_right₀ _ hsqrt3, hM_pt_eq _ (hvmap_lt 0 v), hpts_vmap, htet_zero_apply]
    rw [hpts0_eq]
    exact hcap0_no (h * Real.sqrt 3) (mul_pos hh_pos (Real.sqrt_pos.mpr (by norm_num))) hh_le_s0

end FlatAngleAndRegTet

end Durer.AsymptoticCapBridge

end
