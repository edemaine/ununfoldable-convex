module

public import Durer.Polytope
public import Durer.AsymptoticCapBridge.LensBridge
public import Durer.Champions.Lens87ZeroDeg3.MeshData
public import Durer.Champions.Lens87ZeroDeg3.PolyCert0
public import Durer.Champions.Lens87ZeroDeg3.PolyCert1
public import Durer.Champions.Lens87ZeroDeg3.PolyCert2
public import Durer.Champions.Lens87ZeroDeg3.PolyCert3
public import Durer.Champions.Lens87ZeroDeg3.PolyCert4
public import Durer.Champions.Lens87ZeroDeg3.PolyCert5
public import Durer.Champions.Lens87ZeroDeg3.PolyCert6
public import Durer.Champions.Lens87ZeroDeg3.PolyCert7
public import Durer.Champions.Lens87ZeroDeg3.PolyCert8
public import Durer.Champions.Lens87ZeroDeg3.PolyCert9
public import Durer.Champions.Lens87ZeroDeg3.Top.GeomCert
public import Durer.Champions.Lens87ZeroDeg3.Bot.GeomCert

public section

namespace Durer.Champions.Lens87ZeroDeg3

open Durer Durer.Asymptotic Durer.AsymptoticCapBridge

theorem hLensStruct : lensMesh.checkStructure = true := by decide +kernel

theorem hLensMinDeg4 : checkMinDegree lensMesh.verts.length lensMesh.tris 4 = true := by decide +kernel

theorem hLensDualTree : checkDualTree lensMesh.tris lensDualTree = true := by decide +kernel

theorem hLensConv : ∀ t ∈ lensMesh.tris,
    checkFaceConvexAt lensMesh.verts (lensMesh.ptZ t.1) (lensMesh.ptZ t.2.1) (lensMesh.ptZ t.2.2) = true := by
  intro t ht
  have hsplit : lensMesh.tris =
      (lensMesh.tris.drop 0).take 17 ++ (lensMesh.tris.drop 17).take 17 ++
      (lensMesh.tris.drop 34).take 17 ++ (lensMesh.tris.drop 51).take 17 ++
      (lensMesh.tris.drop 68).take 17 ++ (lensMesh.tris.drop 85).take 17 ++
      (lensMesh.tris.drop 102).take 17 ++ (lensMesh.tris.drop 119).take 17 ++
      (lensMesh.tris.drop 136).take 17 ++ (lensMesh.tris.drop 153).take 17 := by decide
  rw [hsplit] at ht
  simp only [List.mem_append] at ht
  rcases ht with ((((((((h0 | h1) | h2) | h3) | h4) | h5) | h6) | h7) | h8) | h9
  · exact checkFacesConvexSlice_spec lensMesh _ hLensConv_0 t h0
  · exact checkFacesConvexSlice_spec lensMesh _ hLensConv_1 t h1
  · exact checkFacesConvexSlice_spec lensMesh _ hLensConv_2 t h2
  · exact checkFacesConvexSlice_spec lensMesh _ hLensConv_3 t h3
  · exact checkFacesConvexSlice_spec lensMesh _ hLensConv_4 t h4
  · exact checkFacesConvexSlice_spec lensMesh _ hLensConv_5 t h5
  · exact checkFacesConvexSlice_spec lensMesh _ hLensConv_6 t h6
  · exact checkFacesConvexSlice_spec lensMesh _ hLensConv_7 t h7
  · exact checkFacesConvexSlice_spec lensMesh _ hLensConv_8 t h8
  · exact checkFacesConvexSlice_spec lensMesh _ hLensConv_9 t h9

private def checkEdgeInCap (C : CapComplex) (h3 : 3 ≤ C.n) (a b : Fin C.n) : Bool :=
  let p := if a < b then (a, b) else (b, a)
  C.intEdges.contains p || (List.finRange 3).any fun t => p == triRimEdge C.n h3 t

private def checkTriRimCapFast (C : CapComplex) (rimFace : Fin 3 → Fin C.faces.length) : Bool :=
  (C.nRim == 3) &&
  if h3 : 3 ≤ C.n then
    (List.finRange 3).all (fun t =>
      let re := triRimEdge C.n h3 t
      !(C.intEdges.contains re) &&
      (List.finRange C.faces.length).all fun i =>
        (memFaceB re.1 C.faces[i] && memFaceB re.2 C.faces[i]) == (i == rimFace t)) &&
    (List.finRange C.faces.length).all (fun i =>
      let f := C.faces[i]
      (f.1 != f.2.1) && (f.1 != f.2.2) && (f.2.1 != f.2.2) &&
      checkEdgeInCap C h3 f.1 f.2.1 &&
      checkEdgeInCap C h3 f.1 f.2.2 &&
      checkEdgeInCap C h3 f.2.1 f.2.2)
  else false

private lemma checkEdgeInCap_eq {C : CapComplex} {h3 : 3 ≤ C.n} {a b u v : Fin C.n}
    (h : checkEdgeInCap C h3 a b = true) (huv : u < v)
    (hpair : (u = a ∧ v = b) ∨ (u = b ∧ v = a)) :
    (C.intEdges.contains (u, v) || (List.finRange 3).any fun t => (u, v) == triRimEdge C.n h3 t) = true := by
  unfold checkEdgeInCap at h
  rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · simp only [huv, ↓reduceIte] at h; exact h
  · have hnot : ¬ (v < u) := lt_asymm huv
    simp only [hnot, ↓reduceIte] at h; exact h

private lemma checkTriRimCap_of_fast {C : CapComplex} {rimFace : Fin 3 → Fin C.faces.length}
    (hf : checkTriRimCapFast C rimFace = true) : checkTriRimCap C rimFace = true := by
  unfold checkTriRimCapFast at hf
  unfold checkTriRimCap
  have h3 : 3 ≤ C.n := by have := C.nRim_ge; have := C.nRim_le; omega
  simp only [h3, ↓reduceDIte, Bool.and_eq_true, List.all_eq_true] at hf ⊢
  refine ⟨hf.1, hf.2.1, fun i hi => ?_⟩
  have hfi := hf.2.2 i hi
  refine ⟨hfi.1.1.1, fun u _ v _ => ?_⟩
  split_ifs with hcond
  · simp only [Bool.and_eq_true, decide_eq_true_eq, memFaceB, Bool.or_eq_true, beq_iff_eq] at hcond
    obtain ⟨⟨huv, hu⟩, hv⟩ := hcond
    have hne : u ≠ v := ne_of_lt huv
    rcases hu with (rfl | rfl) | rfl <;> rcases hv with (rfl | rfl) | rfl
    · exact absurd rfl hne
    · exact checkEdgeInCap_eq hfi.1.1.2 huv (Or.inl ⟨rfl, rfl⟩)
    · exact checkEdgeInCap_eq hfi.1.2 huv (Or.inl ⟨rfl, rfl⟩)
    · exact checkEdgeInCap_eq hfi.1.1.2 huv (Or.inr ⟨rfl, rfl⟩)
    · exact absurd rfl hne
    · exact checkEdgeInCap_eq hfi.2 huv (Or.inl ⟨rfl, rfl⟩)
    · exact checkEdgeInCap_eq hfi.1.2 huv (Or.inr ⟨rfl, rfl⟩)
    · exact checkEdgeInCap_eq hfi.2 huv (Or.inr ⟨rfl, rfl⟩)
    · exact absurd rfl hne
  · rfl

theorem hTriTop : checkTriRimCap Top.capC rimFaceTop = true :=
  checkTriRimCap_of_fast (by decide +kernel)

theorem hTriBot : checkTriRimCap Bot.capC rimFaceBot = true :=
  checkTriRimCap_of_fast (by decide +kernel)

theorem hLensPart2 : checkTwoCapLensPartition lensMesh (mkTriRimCap Top.capC rimFaceTop hTriTop)
    (mkTriRimCap Bot.capC rimFaceBot hTriBot) vmapTop vmapBot = true := by decide +kernel

theorem hMatchTop : checkIntMeshCapMatch 1 lensMesh Top.capC vmapTop Top.capPR Top.capZR = true := by decide +kernel

theorem hMatchBot : checkIntMeshCapMatch (-1) lensMesh Bot.capC vmapBot Bot.capPR Bot.capZR = true := by decide +kernel

end Durer.Champions.Lens87ZeroDeg3

end
