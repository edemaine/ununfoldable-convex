module

public import Durer.Defs
public import Durer.AsymptoticCapBridge.LargeTetBridge
public import Durer.Champions.Tet2116LowAngle.BaseData
public import Durer.Champions.Tet2116LowAngle.GeomData
public import Durer.Champions.Tet2116LowAngle.GeomCert
public import Durer.Champions.Tet2116LowAngle.RegTetCapCert
public import Durer.Champions.Tet2116LowAngle.RegTetMeshCert
public import Durer.Champions.Tet2116LowAngle.Global

public section

/-!
# Flagship All-Time Lowest-Angle Closed 3D Counterexample (`Tet2116LowAngle`)

Machine-verified, zero-`sorry`, zero-`native_decide` Lean 4 formalization of our all-time
lowest-angle closed 3D rational counterexample to Dürer's conjecture (`SNSF-Q86`, `k = 16`, `d = 6`):
- **Combinatorics**: `V = 2,116`, `E = 6,342`, `F = 4,228`, `MinVertexDegreeGE S 4`
  (4 `V_4`-congruent `531v / 1,057f` equilateral caps on a regular tetrahedron).
- **Maximum face angle**: flat limit `151.847407° < 151.85° < 152°`, transferred to the closed
  strictly convex rational 3D polyhedron via `regTet_asymptotic_counterexample_with_angle`.
- **Non-unfoldability**: 322-node bottom-up hierarchical Mode-A pure-RUP LRAT DAG
  (`2,312,283` total hints, compressed `3.94×` from `9,117,686`).
- **Convexity**: Discrete Local-to-Global Concavity (`checkBaryCap0LocalRaw` on `1,584` interior
  edges instead of `558,096` face-vertex pairs).
-/

namespace Durer.Champions.Tet2116LowAngle

open Durer Durer.Asymptotic Durer.AsymptoticCapBridge

set_option maxRecDepth 4000

private lemma hClosed_cast (C0 : CapComplex)
    (h : (let sf := msort lePairNat (fwdEdges (canonTetTris C0))
          let sr := msort lePairNat (revEdges (canonTetTris C0))
          isStrictlySorted ltPairNat sf && (sf == sr)) = true) :
    (let sf := msort lePairNat (fwdEdges (canonTetTris C0))
     let sr := msort lePairNat (revEdges (canonTetTris C0))
     isStrictlySorted ltPairNat sf && (sf == sr) = true) := h

private lemma tet2116_core (θ : ℝ) (hθ_pos : 0 < θ) (hθ_lt : θ < Real.pi)
    (num : ℤ) (den : ℕ) (hden_pos : 0 < den)
    (hcos_le : Real.cos θ ≤ (num : ℝ) / (den : ℝ))
    (hflat : checkCapFlatMaxAngleAniso26 capC capPR num den = true) :
    ∃ S : Finset E3, S.card = 2116 ∧ Durer.IsRationalPolytope S ∧
      Durer.IsTriangulatedPolytope S ∧ (Durer.faces S).card = 4228 ∧
      Durer.MinVertexDegreeGE S 4 ∧ Durer.MaxFaceAngleLT (Durer.faces S) θ ∧
      Durer.HasNoNet (Durer.faces S) := by
  have hbden : ∀ v : Fin capC.n,
      0 < (capBaryR v).1.2 ∧ 0 < (capBaryR v).2.1.2 ∧ 0 < (capBaryR v).2.2.2 := by
    have h := hBaryCap0Local
    unfold checkBaryCap0LocalRaw at h
    simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
    intro v
    have hv := h.1.1.1.1.1.1.1 v (List.mem_finRange v)
    exact ⟨hv.1, hv.2.1, hv.2.2.1⟩
  have hsum_pre : ∀ v : Fin capC.n,
      (capBaryR v).1.toQ + (capBaryR v).2.1.toQ + (capBaryR v).2.2.toQ = 1 := by
    have h := hBaryCap0Local
    unfold checkBaryCap0LocalRaw at h
    simp only [Bool.and_eq_true, List.all_eq_true] at h
    intro v
    have hs := RawRat.eqB_sound (h.1.1.1.1.1.2 v (List.mem_finRange v))
    have h1 : 0 < (capBaryR v).1.2 := (hbden v).1
    have h2 : 0 < (capBaryR v).2.1.2 := (hbden v).2.1
    have h3 : 0 < (capBaryR v).2.2.2 := (hbden v).2.2
    rw [RawRat.toR_add (Nat.mul_pos h1 h2) h3, RawRat.toR_add h1 h2] at hs
    have h01 : RawRat.toR (1, (1 : ℕ)) = (1 : ℝ) := by simp [RawRat.toR]
    rw [h01, ← RawRat.toQ_cast, ← RawRat.toQ_cast, ← RawRat.toQ_cast] at hs
    exact_mod_cast hs
  have hinj : Function.Injective (fun v : Fin capC.n =>
      ((capBaryR v).1.toQ, (capBaryR v).2.1.toQ, (capBaryR v).2.2.toQ)) :=
    baryQ_injective_of_anisoPR capBaryR hbden hsum_pre capAC.P_inj
  have hb := checkBaryCap0LocalRaw_sound capC (by decide) capBaryR capZR capNbrs capLeftF hinj hBaryCap0Local
  rcases hb with ⟨hr0, hr1, hr2, hz0, hz1, hz2, hsum, hint, hinj', hccw, hconc⟩
  have hflat_ang := cap0_flat_angle_lt_of_check capC capBaryR hbden hsum
    (le_of_lt hθ_pos) (le_of_lt hθ_lt) hcos_le hflat
  obtain ⟨s₀, hs₀, hno⟩ := hCap_noNet
  have hcap0_noNet : ∃ s₀ : ℝ, 0 < s₀ ∧ ∀ s : ℝ, 0 < s → s ≤ s₀ →
      ∀ ψ, ¬ IsNet (capC.faceFinsets (fun v =>
        regTetCap0Pt ((capBaryR v).1.toQ, (capBaryR v).2.1.toQ, (capBaryR v).2.2.toQ)
          (capZR v).toQ (s / Real.sqrt 3))) ψ := by
    refine ⟨s₀, hs₀, fun s hs0 hs => ?_⟩
    have hEq := baryToPQRaw_capFaceFinsets_eq capC capBaryR capZR
      (hden := hDen) (hdist := hDist) (hpos := hPos)
      (hfdist := hFDist) (hshared := hShared) (hopp := hOpp)
      hbden hsum s
    rw [← hEq]
    exact (hno s hs0 hs).2
  have hflen : capC.faces.length = 1057 := by decide +kernel
  have hClosed' := hClosed_cast capC hClosed
  have hres := regTet_asymptotic_counterexample_with_angle capC rfl (by decide)
    (fun v => ((capBaryR v).1.toQ, (capBaryR v).2.1.toQ, (capBaryR v).2.2.toQ))
    (fun v => (capZR v).toQ)
    tetDualTree 4 (by decide) θ
    hTrisValid hClosed' hMinDeg4 hDualTree hPart4
    hr0 hr1 hr2 hz0 hz1 hz2 hsum hint hinj' hccw hconc
    hflat_ang hcap0_noNet
  obtain ⟨S, hcard, hrat, htri, hfc, hdeg, hang, hno⟩ := hres
  refine ⟨S, ?_, hrat, htri, ?_, hdeg, hang, hno⟩
  · have hn : capC.n = 531 := rfl; omega
  · rw [hfc, hflen]

/-- **Flagship 2,116v / 4,228f Counterexample with Max Face Angle `< 151.85°`**
(`3037 * π / 3600`, flat limit `151.847407°`). -/
theorem tet2116_lowAngle_15185 :
    ∃ S : Finset E3, S.card = 2116 ∧ Durer.IsRationalPolytope S ∧
      Durer.IsTriangulatedPolytope S ∧ (Durer.faces S).card = 4228 ∧
      Durer.MinVertexDegreeGE S 4 ∧
      Durer.MaxFaceAngleLT (Durer.faces S) (3037 * Real.pi / 3600) ∧
      Durer.HasNoNet (Durer.faces S) :=
  tet2116_core (3037 * Real.pi / 3600) (by positivity) (by linarith [Real.pi_pos])
    (-88171) 100000 (by decide) cos_15185_deg_le hFlatMaxAngle15185

/-- **Flagship 2,116v / 4,228f Lowest-Angle Counterexample (`< 152°`):**
Exists a 2,116-vertex, 4,228-face strictly convex rational triangulated polyhedron with
minimum vertex degree `≥ 4` and every face angle strictly `< 152°` admitting no edge-unfolding net. -/
theorem tet2116_lowAngle_counterexample :
    ∃ S : Finset E3, S.card = 2116 ∧ Durer.IsRationalPolytope S ∧
      Durer.IsTriangulatedPolytope S ∧ (Durer.faces S).card = 4228 ∧
      Durer.MinVertexDegreeGE S 4 ∧
      Durer.MaxFaceAngleLT (Durer.faces S) (152 * Real.pi / 180) ∧
      Durer.HasNoNet (Durer.faces S) := by
  obtain ⟨S, hcard, hrat, htri, hfc, hdeg, hang, hno⟩ := tet2116_lowAngle_15185
  refine ⟨S, hcard, hrat, htri, hfc, hdeg, fun T hT p hp q hq r hr hpq hpr hqr => ?_, hno⟩
  exact lt_trans (hang T hT p hp q hq r hr hpq hpr hqr) (by linarith [Real.pi_pos])

/-- **Refutation of Dürer's Conjecture (`¬ Durer.DurerConjecture`)**
via the 2,116v / 4,228f `< 151.85°` regular tetrahedron. -/
theorem not_durerConjecture_by_tet2116 : ¬ Durer.DurerConjecture := by
  intro h
  obtain ⟨S, _, _, hpoly, _, _, _, hno⟩ := tet2116_lowAngle_counterexample
  obtain ⟨φ, hφ⟩ := h S hpoly
  exact hno.2 φ hφ

end Durer.Champions.Tet2116LowAngle

end
