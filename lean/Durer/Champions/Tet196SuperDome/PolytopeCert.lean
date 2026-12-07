module

public import Durer.Champions.Tet196SuperDome.Data
public import Durer.Champions.Tet196SuperDome.PolytopeConv0
public import Durer.Champions.Tet196SuperDome.PolytopeConv1
public import Durer.Champions.Tet196SuperDome.PolytopeConv2
public import Durer.Champions.Tet196SuperDome.PolytopeConv3
public import Durer.Champions.Tet196SuperDome.PolytopeConv4
public import Durer.Champions.Tet196SuperDome.PolytopeConv5
public import Durer.Champions.Tet196SuperDome.PolytopeConv6
public import Durer.Champions.Tet196SuperDome.PolytopeConv7

public section

namespace Durer.Champions.Tet196SuperDome

open Durer Durer.Finite3DCapBridge

theorem hstruct : mesh.checkStructure = true := by decide +kernel

theorem hconv : ∀ t ∈ mesh.tris,
    checkFaceConvexAt mesh.verts (mesh.ptZ t.1) (mesh.ptZ t.2.1) (mesh.ptZ t.2.2) = true := by
  intro t ht
  have hsplit : mesh.tris =
      mesh.tris.take 49 ++ (mesh.tris.drop 49).take 49 ++
      (mesh.tris.drop 98).take 49 ++ (mesh.tris.drop 147).take 49 ++
      (mesh.tris.drop 196).take 49 ++ (mesh.tris.drop 245).take 49 ++
      (mesh.tris.drop 294).take 49 ++ mesh.tris.drop 343 := by
    have h1 := (List.take_append_drop 49 mesh.tris).symm
    have h2 := (List.take_append_drop 49 (mesh.tris.drop 49)).symm
    have h3 := (List.take_append_drop 49 (mesh.tris.drop 98)).symm
    have h4 := (List.take_append_drop 49 (mesh.tris.drop 147)).symm
    have h5 := (List.take_append_drop 49 (mesh.tris.drop 196)).symm
    have h6 := (List.take_append_drop 49 (mesh.tris.drop 245)).symm
    have h7 := (List.take_append_drop 49 (mesh.tris.drop 294)).symm
    simp only [List.drop_drop] at h2 h3 h4 h5 h6 h7
    conv_lhs => rw [h1, h2, h3, h4, h5, h6, h7]
    simp [List.append_assoc]
  rw [hsplit] at ht
  simp only [List.mem_append] at ht
  rcases ht with ((((((h | h) | h) | h) | h) | h) | h) | h
  · simpa [checkFacesConvexSlice, BitTree.getD_ofList, IntMesh.ptZ] using List.all_eq_true.mp hconv0 t h
  · simpa [checkFacesConvexSlice, BitTree.getD_ofList, IntMesh.ptZ] using List.all_eq_true.mp hconv1 t h
  · simpa [checkFacesConvexSlice, BitTree.getD_ofList, IntMesh.ptZ] using List.all_eq_true.mp hconv2 t h
  · simpa [checkFacesConvexSlice, BitTree.getD_ofList, IntMesh.ptZ] using List.all_eq_true.mp hconv3 t h
  · simpa [checkFacesConvexSlice, BitTree.getD_ofList, IntMesh.ptZ] using List.all_eq_true.mp hconv4 t h
  · simpa [checkFacesConvexSlice, BitTree.getD_ofList, IntMesh.ptZ] using List.all_eq_true.mp hconv5 t h
  · simpa [checkFacesConvexSlice, BitTree.getD_ofList, IntMesh.ptZ] using List.all_eq_true.mp hconv6 t h
  · simpa [checkFacesConvexSlice, BitTree.getD_ofList, IntMesh.ptZ] using List.all_eq_true.mp hconv7 t h

theorem hminDeg4 : checkMinDegree mesh.verts.length mesh.tris 4 = true := by decide +kernel
theorem hdualTree : checkDualTree mesh.tris dualTree = true := by decide +kernel
theorem h4cap : checkFourCapTet mesh cap0 vmaps = true := by decide +kernel
theorem hFD : checkCapFanData cap0 fan0 = true := by decide +kernel
theorem hfacesDistinct : checkCapFacesDistinct cap0 = true := by decide +kernel
theorem hsharedEdgesInt : checkCapSharedEdgesInt cap0 = true := by decide +kernel

end Durer.Champions.Tet196SuperDome

end
