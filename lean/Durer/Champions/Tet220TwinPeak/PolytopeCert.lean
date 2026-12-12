module

public import Durer.FeatureSize
public import Durer.Champions.Tet220TwinPeak.Data
public import Durer.Champions.Tet220TwinPeak.PolytopeConv0
public import Durer.Champions.Tet220TwinPeak.PolytopeConv1
public import Durer.Champions.Tet220TwinPeak.PolytopeConv2
public import Durer.Champions.Tet220TwinPeak.PolytopeConv3
public import Durer.Champions.Tet220TwinPeak.PolytopeFeat0
public import Durer.Champions.Tet220TwinPeak.PolytopeFeat1
public import Durer.Champions.Tet220TwinPeak.PolytopeFeat2
public import Durer.Champions.Tet220TwinPeak.PolytopeFeat3
public import Durer.Champions.Tet220TwinPeak.PolytopeEdge0
public import Durer.Champions.Tet220TwinPeak.PolytopeEdge1
public import Durer.Champions.Tet220TwinPeak.PolytopeEdge2
public import Durer.Champions.Tet220TwinPeak.PolytopeEdge3

public section

namespace Durer.Champions.Tet220TwinPeak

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
    (decide (distSqZ p q ≤ 926336713898529563388567880069503262826159877325124512315660672063305037119488) && ((p == q) || decide (130489389365543565618769170110022190595275303462038820564624812136989181139 ≤ distSqZ p q))) = true := by
  intro p hp q hq
  rw [hverts_split] at hp
  simp only [List.mem_append] at hp
  rcases hp with ((h | h) | h) | h
  · exact checkVertPairsSlice_spec _ mesh.verts 130489389365543565618769170110022190595275303462038820564624812136989181139 926336713898529563388567880069503262826159877325124512315660672063305037119488 hedge0 p h q hq
  · exact checkVertPairsSlice_spec _ mesh.verts 130489389365543565618769170110022190595275303462038820564624812136989181139 926336713898529563388567880069503262826159877325124512315660672063305037119488 hedge1 p h q hq
  · exact checkVertPairsSlice_spec _ mesh.verts 130489389365543565618769170110022190595275303462038820564624812136989181139 926336713898529563388567880069503262826159877325124512315660672063305037119488 hedge2 p h q hq
  · exact checkVertPairsSlice_spec _ mesh.verts 130489389365543565618769170110022190595275303462038820564624812136989181139 926336713898529563388567880069503262826159877325124512315660672063305037119488 hedge3 p h q hq

theorem hEdgeRatio : checkEdgeRatio mesh.verts 130489389365543565618769170110022190595275303462038820564624812136989181139 926336713898529563388567880069503262826159877325124512315660672063305037119488 1 85 = true :=
  checkEdgeRatio_of_pairs mesh.verts 130489389365543565618769170110022190595275303462038820564624812136989181139 926336713898529563388567880069503262826159877325124512315660672063305037119488 1 85 (by decide) (by decide) (by decide) hpairs_all

theorem hDiamSq : checkDiamSqLE mesh.verts 926336713898529563388567880069503262826159877325124512315660672063305037119488 = true :=
  checkDiamSqLE_of_pairs mesh.verts 130489389365543565618769170110022190595275303462038820564624812136989181139 926336713898529563388567880069503262826159877325124512315660672063305037119488 (by decide) hpairs_all

theorem hfeatThr : (0 : ℤ) ≤ 7761805457032403598226895886375001837 ∧ 1 * 1 * 926336713898529563388567880069503262826159877325124512315660672063305037119488 ≤ ((124 : ℤ) * (124 : ℤ)) * (7761805457032403598226895886375001837 * 7761805457032403598226895886375001837) :=
  (checkFeatureSizeSlice_spec mesh _ 926336713898529563388567880069503262826159877325124512315660672063305037119488 1 124 7761805457032403598226895886375001837 hfeat0).1

theorem hfeat : ∀ t ∈ mesh.tris,
    (t.1 < t.2.1 → checkEdgeFeatureAllVerts mesh.verts (mesh.ptZ t.1) (mesh.ptZ t.2.1) (1 * 1 * 926336713898529563388567880069503262826159877325124512315660672063305037119488) ((124 : ℤ) * (124 : ℤ)) 7761805457032403598226895886375001837 = true) ∧
    (t.2.1 < t.2.2 → checkEdgeFeatureAllVerts mesh.verts (mesh.ptZ t.2.1) (mesh.ptZ t.2.2) (1 * 1 * 926336713898529563388567880069503262826159877325124512315660672063305037119488) ((124 : ℤ) * (124 : ℤ)) 7761805457032403598226895886375001837 = true) ∧
    (t.2.2 < t.1 → checkEdgeFeatureAllVerts mesh.verts (mesh.ptZ t.2.2) (mesh.ptZ t.1) (1 * 1 * 926336713898529563388567880069503262826159877325124512315660672063305037119488) ((124 : ℤ) * (124 : ℤ)) 7761805457032403598226895886375001837 = true) := by
  intro t ht
  rw [htris_split] at ht
  simp only [List.mem_append] at ht
  rcases ht with ((h | h) | h) | h
  · exact (checkFeatureSizeSlice_spec mesh _ 926336713898529563388567880069503262826159877325124512315660672063305037119488 1 124 7761805457032403598226895886375001837 hfeat0).2 t h
  · exact (checkFeatureSizeSlice_spec mesh _ 926336713898529563388567880069503262826159877325124512315660672063305037119488 1 124 7761805457032403598226895886375001837 hfeat1).2 t h
  · exact (checkFeatureSizeSlice_spec mesh _ 926336713898529563388567880069503262826159877325124512315660672063305037119488 1 124 7761805457032403598226895886375001837 hfeat2).2 t h
  · exact (checkFeatureSizeSlice_spec mesh _ 926336713898529563388567880069503262826159877325124512315660672063305037119488 1 124 7761805457032403598226895886375001837 hfeat3).2 t h

theorem hminDeg3 : checkMinDegree mesh.verts.length mesh.tris 3 = true := by decide +kernel
theorem hdualTree : checkDualTree mesh.tris dualTree = true := by decide +kernel
theorem h4cap : checkFourCapTet mesh cap0 vmaps = true := by decide +kernel
theorem hFD : checkCapFanData cap0 fan0 = true := by decide +kernel
theorem hfacesDistinct : checkCapFacesDistinct cap0 = true := by decide +kernel
theorem hsharedEdgesInt : checkCapSharedEdgesInt cap0 = true := by decide +kernel

end Durer.Champions.Tet220TwinPeak

end
