module

public import Durer.FeatureSize
public import Durer.Champions.Tet220MaxFeature.Data
public import Durer.Champions.Tet220MaxFeature.PolytopeConv0
public import Durer.Champions.Tet220MaxFeature.PolytopeConv1
public import Durer.Champions.Tet220MaxFeature.PolytopeConv2
public import Durer.Champions.Tet220MaxFeature.PolytopeConv3
public import Durer.Champions.Tet220MaxFeature.PolytopeFeat0
public import Durer.Champions.Tet220MaxFeature.PolytopeFeat1
public import Durer.Champions.Tet220MaxFeature.PolytopeFeat2
public import Durer.Champions.Tet220MaxFeature.PolytopeFeat3
public import Durer.Champions.Tet220MaxFeature.PolytopeEdge0
public import Durer.Champions.Tet220MaxFeature.PolytopeEdge1
public import Durer.Champions.Tet220MaxFeature.PolytopeEdge2
public import Durer.Champions.Tet220MaxFeature.PolytopeEdge3

public section

namespace Durer.Champions.Tet220MaxFeature

open Durer Durer.Finite3DCapBridge

theorem hstruct : mesh.checkStructure = true := by decide +kernel

private lemma htris_split : mesh.tris = mesh.tris.take 109 ++ (mesh.tris.drop 109).take 109 ++
    (mesh.tris.drop 218).take 109 ++ mesh.tris.drop 327 := by
  have h1 := (List.take_append_drop 109 mesh.tris).symm
  have h2 := (List.take_append_drop 109 (mesh.tris.drop 109)).symm
  have h3 := (List.take_append_drop 109 (mesh.tris.drop 218)).symm
  simp only [List.drop_drop] at h2 h3
  conv_lhs => rw [h1, h2, h3]
  simp [List.append_assoc]

theorem hconv : ∀ t ∈ mesh.tris,
    checkFaceConvexAt mesh.verts (mesh.ptZ t.1) (mesh.ptZ t.2.1) (mesh.ptZ t.2.2) = true := by
  intro t ht
  rw [htris_split] at ht
  simp only [List.mem_append] at ht
  rcases ht with ((h | h) | h) | h
  · simpa [checkFacesConvexSlice, BitTree.getD_ofList, IntMesh.ptZ] using List.all_eq_true.mp hconv0 t h
  · simpa [checkFacesConvexSlice, BitTree.getD_ofList, IntMesh.ptZ] using List.all_eq_true.mp hconv1 t h
  · simpa [checkFacesConvexSlice, BitTree.getD_ofList, IntMesh.ptZ] using List.all_eq_true.mp hconv2 t h
  · simpa [checkFacesConvexSlice, BitTree.getD_ofList, IntMesh.ptZ] using List.all_eq_true.mp hconv3 t h

private lemma hverts_split : mesh.verts = mesh.verts.take 55 ++ (mesh.verts.drop 55).take 55 ++
    (mesh.verts.drop 110).take 55 ++ mesh.verts.drop 165 := by
  have h1 := (List.take_append_drop 55 mesh.verts).symm
  have h2 := (List.take_append_drop 55 (mesh.verts.drop 55)).symm
  have h3 := (List.take_append_drop 55 (mesh.verts.drop 110)).symm
  simp only [List.drop_drop] at h2 h3
  conv_lhs => rw [h1, h2, h3]
  simp [List.append_assoc]

private lemma hpairs_all : ∀ p ∈ mesh.verts, ∀ q ∈ mesh.verts,
    (decide (distSqZ p q ≤ 2361183241434822606848) && ((p == q) || decide (44909997939897296 ≤ distSqZ p q))) = true := by
  intro p hp q hq
  rw [hverts_split] at hp
  simp only [List.mem_append] at hp
  rcases hp with ((h | h) | h) | h
  · exact checkVertPairsSlice_spec _ mesh.verts 44909997939897296 2361183241434822606848 hedge0 p h q hq
  · exact checkVertPairsSlice_spec _ mesh.verts 44909997939897296 2361183241434822606848 hedge1 p h q hq
  · exact checkVertPairsSlice_spec _ mesh.verts 44909997939897296 2361183241434822606848 hedge2 p h q hq
  · exact checkVertPairsSlice_spec _ mesh.verts 44909997939897296 2361183241434822606848 hedge3 p h q hq

theorem hEdgeRatio : checkEdgeRatio mesh.verts 44909997939897296 2361183241434822606848 1 230 = true :=
  checkEdgeRatio_of_pairs mesh.verts 44909997939897296 2361183241434822606848 1 230 (by decide) (by decide) (by decide) hpairs_all

theorem hDiamSq : checkDiamSqLE mesh.verts 2361183241434822606848 = true :=
  checkDiamSqLE_of_pairs mesh.verts 44909997939897296 2361183241434822606848 (by decide) hpairs_all

theorem hfeatThr : (0 : ℤ) ≤ 33123387 ∧ 1 * 1 * 2361183241434822606848 ≤ ((1467 : ℤ) * (1467 : ℤ)) * (33123387 * 33123387) :=
  (checkFeatureSizeSlice_spec mesh _ 2361183241434822606848 1 1467 33123387 hfeat0).1

theorem hfeat : ∀ t ∈ mesh.tris,
    (t.1 < t.2.1 → checkEdgeFeatureAllVerts mesh.verts (mesh.ptZ t.1) (mesh.ptZ t.2.1) (1 * 1 * 2361183241434822606848) ((1467 : ℤ) * (1467 : ℤ)) 33123387 = true) ∧
    (t.2.1 < t.2.2 → checkEdgeFeatureAllVerts mesh.verts (mesh.ptZ t.2.1) (mesh.ptZ t.2.2) (1 * 1 * 2361183241434822606848) ((1467 : ℤ) * (1467 : ℤ)) 33123387 = true) ∧
    (t.2.2 < t.1 → checkEdgeFeatureAllVerts mesh.verts (mesh.ptZ t.2.2) (mesh.ptZ t.1) (1 * 1 * 2361183241434822606848) ((1467 : ℤ) * (1467 : ℤ)) 33123387 = true) := by
  intro t ht
  rw [htris_split] at ht
  simp only [List.mem_append] at ht
  rcases ht with ((h | h) | h) | h
  · exact (checkFeatureSizeSlice_spec mesh _ 2361183241434822606848 1 1467 33123387 hfeat0).2 t h
  · exact (checkFeatureSizeSlice_spec mesh _ 2361183241434822606848 1 1467 33123387 hfeat1).2 t h
  · exact (checkFeatureSizeSlice_spec mesh _ 2361183241434822606848 1 1467 33123387 hfeat2).2 t h
  · exact (checkFeatureSizeSlice_spec mesh _ 2361183241434822606848 1 1467 33123387 hfeat3).2 t h

theorem hminDeg4 : checkMinDegree mesh.verts.length mesh.tris 4 = true := by decide +kernel
theorem hdualTree : checkDualTree mesh.tris dualTree = true := by decide +kernel
theorem h4cap : checkFourCapTet mesh cap0 vmaps = true := by decide +kernel
theorem hFD : checkCapFanData cap0 fan0 = true := by decide +kernel
theorem hfacesDistinct : checkCapFacesDistinct cap0 = true := by decide +kernel
theorem hsharedEdgesInt : checkCapSharedEdgesInt cap0 = true := by decide +kernel

end Durer.Champions.Tet220MaxFeature

end
