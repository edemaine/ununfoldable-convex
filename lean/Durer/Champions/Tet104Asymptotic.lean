module

public import Durer.Defs
public import Durer.AsymptoticCapBridge
public import Durer.Champions.Tet104Asymptotic.RegTet.NoNet
public import Durer.Champions.Tet104Asymptotic.RegTet.RegTetCert
public import Durer.Champions.Tet104Asymptotic.Shallow.Top.NoNet
public import Durer.Champions.Tet104Asymptotic.Shallow.Bot0.NoNet
public import Durer.Champions.Tet104Asymptotic.Shallow.Bot1.NoNet
public import Durer.Champions.Tet104Asymptotic.Shallow.Bot2.NoNet
public import Durer.Champions.Tet104Asymptotic.Shallow.PolytopeCert

public section

/-!
# Flagship Champion: 104-Vertex Zero-Degree-3 Tetrahedron (`Tet104Asymptotic`)

Machine-verified, zero-`sorry`, zero-`native_decide` Lean 4 formalization of:
1. **`tet104_asymptotic_counterexample`**: smallest zero-degree-3 closed triangulated rational
   regular tetrahedron (`104v / 204f`, `MinVertexDegreeGE S 4`, `HasNoNet (faces S)`), built
   from four congruent `28v / 51f` caps (Mode A+B pure-RUP LRAT: 417 edges + 5 fans, 285,891 hints).
2. **`not_durerConjecture_by_tet104 : ¬ Durer.DurerConjecture`**.
3. **`not_strongFlatDurer_by_tet104 : ¬ Durer.StrongFlatDurer`** via the strictly convex closed
   `104v / 204f` 4-cap shallow tetrahedron squeezed along `e₃` (Mode A+B pure-RUP LRAT across all
   4 caps: 461,027 hints).
-/

namespace Durer.Champions.Tet104Asymptotic

open Durer Durer.Asymptotic Durer.AsymptoticCapBridge

private lemma let2_and_eq_true {α : Type*} (a b : α) (f : α → Bool) (g : α → α → Bool)
    (h : (let x := a; let y := b; f x && g x y) = true) :
    (let x := a; let y := b; (f x && decide (g x y = true)) = true) := by
  simpa using h

/-- **Flagship 104v/204f Zero-Degree-3 Rational Counterexample to Dürer's Conjecture:**
Exists a 104-vertex, 204-face strictly convex rational triangulated polyhedron with minimum
vertex degree `≥ 4` admitting no edge-unfolding net. -/
theorem tet104_asymptotic_counterexample :
    ∃ S : Finset E3, S.card = 104 ∧ Durer.IsRationalPolytope S ∧
      Durer.IsTriangulatedPolytope S ∧ (Durer.faces S).card = 204 ∧
      Durer.MinVertexDegreeGE S 4 ∧ Durer.HasNoNet (Durer.faces S) := by
  have hb := checkBaryCap0Raw_sound RegTet.capC (by decide) RegTet.capBaryR RegTet.capZR RegTet.hBaryCap0
  rcases hb with ⟨hr0, hr1, hr2, hz0, hz1, hz2, hsum, hint, hinj, hccw, hconc⟩
  have hbden : ∀ v : Fin RegTet.capC.n,
      0 < (RegTet.capBaryR v).1.2 ∧ 0 < (RegTet.capBaryR v).2.1.2 ∧ 0 < (RegTet.capBaryR v).2.2.2 := by
    have h := RegTet.hBaryCap0
    unfold checkBaryCap0Raw at h
    simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
    intro v
    have hv := h.1.1.1.1.1.1 v (List.mem_finRange v)
    exact ⟨hv.1, hv.2.1, hv.2.2.1⟩
  obtain ⟨s₀, hs₀, hno⟩ := RegTet.hCap_noNet
  have hcap0_noNet : ∃ s₀ : ℝ, 0 < s₀ ∧ ∀ s : ℝ, 0 < s → s ≤ s₀ →
      ∀ ψ, ¬ IsNet (RegTet.capC.faceFinsets (fun v =>
        regTetCap0Pt ((RegTet.capBaryR v).1.toQ, (RegTet.capBaryR v).2.1.toQ, (RegTet.capBaryR v).2.2.toQ)
          (RegTet.capZR v).toQ (s / Real.sqrt 3))) ψ := by
    refine ⟨s₀, hs₀, fun s hs0 hs => ?_⟩
    have hEq := baryToPQRaw_capFaceFinsets_eq RegTet.capC RegTet.capBaryR RegTet.capZR
      (hden := RegTet.hDen) (hdist := RegTet.hDist) (hpos := RegTet.hPos)
      (hfdist := RegTet.hFDist) (hshared := RegTet.hShared) (hopp := RegTet.hOpp)
      hbden hsum s
    rw [← hEq]
    exact (hno s hs0 hs).2
  have hClosed' := let2_and_eq_true
    (msort lePairNat (fwdEdges (canonTetTris RegTet.capC)))
    (msort lePairNat (revEdges (canonTetTris RegTet.capC)))
    (isStrictlySorted ltPairNat) (fun sf sr => sf == sr) RegTet.hClosed
  obtain ⟨S, hcard, hrat, hpoly, hfc, hdeg, hnoS⟩ :=
    regTet_asymptotic_counterexample RegTet.capC rfl (by decide)
      (fun v => ((RegTet.capBaryR v).1.toQ, (RegTet.capBaryR v).2.1.toQ, (RegTet.capBaryR v).2.2.toQ))
      (fun v => (RegTet.capZR v).toQ) RegTet.tetDualTree 4 (by decide)
      RegTet.hTrisValid hClosed' RegTet.hMinDeg4 RegTet.hDualTree RegTet.hPart4
      hr0 hr1 hr2 hz0 hz1 hz2 hsum hint hinj hccw hconc hcap0_noNet
  have h104 : 4 + 4 * (RegTet.capC.n - 3) = 104 := by decide
  have h204 : 4 * RegTet.capC.faces.length = 204 := by decide
  exact ⟨S, hcard.trans h104, hrat, hpoly, hfc.trans h204, hdeg, hnoS⟩

/-- **Refutation of Dürer's Conjecture (`¬ Durer.DurerConjecture`)**
via the 104v/204f zero-degree-3 regular tetrahedron. -/
theorem not_durerConjecture_by_tet104 : ¬ Durer.DurerConjecture := by
  intro h
  obtain ⟨S, _, _, hpoly, _, _, hno⟩ := tet104_asymptotic_counterexample
  obtain ⟨φ, hφ⟩ := h S hpoly
  exact hno.2 φ hφ

/-- **Refutation of the Strong Flat Dürer Conjecture (`¬ Durer.StrongFlatDurer`)**
via the 104v/204f strictly convex 4-cap shallow tetrahedron squeezed along `e₃`. -/
theorem not_strongFlatDurer_by_tet104 : ¬ Durer.StrongFlatDurer := by
  intro hStrong
  have he3 : ‖e₃‖ = 1 := by simp [e₃]
  have hpoly := Shallow.shallowMesh.isTriangulatedPolytope_of_checks Shallow.hShallowStruct Shallow.hShallowConv
  have hpart4 : checkFourCapPartitionTris Shallow.shallowMesh.tris (fun k => (Shallow.shallowAC k).C)
      Shallow.shallowVmaps = true := by
    have heq : (fun k => (Shallow.shallowAC k).C) = Shallow.shallowCapC := by
      funext k; fin_cases k <;> rfl
    rw [heq]
    exact Shallow.hShallowPart4
  have hpts_match : ∀ (k : Fin 4) (s : ℝ) (v : Fin (Shallow.shallowAC k).C.n),
      squeeze e₃ s (Shallow.shallowMesh.pt ((Shallow.shallowVmaps k).getD v.val 0)) =
        (Shallow.shallowAC k).pts (Shallow.shallowFrames k) s v := by
    intro k s v
    fin_cases k
    · exact checkIntMeshCapMatch_vertical Shallow.shallowMesh Shallow.Top.capC Shallow.vmapTop
        Shallow.Top.capPR Shallow.Top.capZR
        (hden := Shallow.Top.hDen) (hdist := Shallow.Top.hDist) (hpos := Shallow.Top.hPos)
        (hfdist := Shallow.Top.hFDist) (hshared := Shallow.Top.hShared) (hopp := Shallow.Top.hOpp)
        Shallow.hMatchTop s v
    · exact checkIntMeshCapMatch_verticalNeg Shallow.shallowMesh Shallow.Bot0.capC Shallow.vmapBot0
        Shallow.Bot0.capPR Shallow.Bot0.capZR
        (hden := Shallow.Bot0.hDen) (hdist := Shallow.Bot0.hDist) (hpos := Shallow.Bot0.hPos)
        (hfdist := Shallow.Bot0.hFDist) (hshared := Shallow.Bot0.hShared) (hopp := Shallow.Bot0.hOpp)
        Shallow.hMatchBot0 s v
    · exact checkIntMeshCapMatch_verticalNeg Shallow.shallowMesh Shallow.Bot1.capC Shallow.vmapBot1
        Shallow.Bot1.capPR Shallow.Bot1.capZR
        (hden := Shallow.Bot1.hDen) (hdist := Shallow.Bot1.hDist) (hpos := Shallow.Bot1.hPos)
        (hfdist := Shallow.Bot1.hFDist) (hshared := Shallow.Bot1.hShared) (hopp := Shallow.Bot1.hOpp)
        Shallow.hMatchBot1 s v
    · exact checkIntMeshCapMatch_verticalNeg Shallow.shallowMesh Shallow.Bot2.capC Shallow.vmapBot2
        Shallow.Bot2.capPR Shallow.Bot2.capZR
        (hden := Shallow.Bot2.hDen) (hdist := Shallow.Bot2.hDist) (hpos := Shallow.Bot2.hPos)
        (hfdist := Shallow.Bot2.hFDist) (hshared := Shallow.Bot2.hShared) (hopp := Shallow.Bot2.hOpp)
        Shallow.hMatchBot2 s v
  have hcap_noNet : ∀ k : Fin 4, ∃ s_k : ℝ, 0 < s_k ∧
      ∀ s : ℝ, 0 < s → s ≤ s_k → HasNoNet ((Shallow.shallowAC k).capFaceFinsets (Shallow.shallowFrames k) s) := by
    intro k
    fin_cases k
    · exact Shallow.Top.hCap_noNet
    · exact Shallow.Bot0.hCap_noNet
    · exact Shallow.Bot1.hCap_noNet
    · exact Shallow.Bot2.hCap_noNet
  obtain ⟨s₀, hs₀, hno⟩ := shallow_four_cap_no_isNet_squeezed Shallow.shallowMesh
    Shallow.shallowAC Shallow.shallowFrames Shallow.shallowVmaps
    Shallow.hShallowStruct Shallow.hShallowConv hpart4 hpts_match hcap_noNet
  obtain ⟨s₁, hs₁, hnet⟩ := hStrong Shallow.shallowMesh.vertSet hpoly e₃ he3
  set s := min s₀ s₁
  have hs_pos : 0 < s := lt_min hs₀ hs₁
  obtain ⟨φ, hφ⟩ := hnet s hs_pos (min_le_right _ _)
  exact hno s hs_pos (min_le_left _ _) φ hφ

end Durer.Champions.Tet104Asymptotic

end
