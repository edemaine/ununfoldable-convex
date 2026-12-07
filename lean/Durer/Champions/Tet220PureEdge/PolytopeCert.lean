module

public import Durer.Champions.Tet220PureEdge.Data
public import Durer.Champions.Tet220PureEdge.PolytopeConv0
public import Durer.Champions.Tet220PureEdge.PolytopeConv1
public import Durer.Champions.Tet220PureEdge.PolytopeConv2
public import Durer.Champions.Tet220PureEdge.PolytopeConv3

public section

namespace Durer.Champions.Tet220PureEdge

open Durer Durer.Finite3DCapBridge

theorem hstruct : mesh.checkStructure = true := by decide +kernel

theorem hconv : ∀ t ∈ mesh.tris,
    checkFaceConvexAt mesh.verts (mesh.ptZ t.1) (mesh.ptZ t.2.1) (mesh.ptZ t.2.2) = true := by
  intro t ht
  have hsplit : mesh.tris = mesh.tris.take 109 ++ (mesh.tris.drop 109).take 109 ++
      (mesh.tris.drop 218).take 109 ++ mesh.tris.drop 327 := by
    have h1 := (List.take_append_drop 109 mesh.tris).symm
    have h2 := (List.take_append_drop 109 (mesh.tris.drop 109)).symm
    have h3 := (List.take_append_drop 109 (mesh.tris.drop 218)).symm
    simp only [List.drop_drop] at h2 h3
    conv_lhs => rw [h1, h2, h3]
    simp [List.append_assoc]
  rw [hsplit] at ht
  simp only [List.mem_append] at ht
  rcases ht with ((h | h) | h) | h
  · simpa [checkFacesConvexSlice, BitTree.getD_ofList, IntMesh.ptZ] using List.all_eq_true.mp hconv0 t h
  · simpa [checkFacesConvexSlice, BitTree.getD_ofList, IntMesh.ptZ] using List.all_eq_true.mp hconv1 t h
  · simpa [checkFacesConvexSlice, BitTree.getD_ofList, IntMesh.ptZ] using List.all_eq_true.mp hconv2 t h
  · simpa [checkFacesConvexSlice, BitTree.getD_ofList, IntMesh.ptZ] using List.all_eq_true.mp hconv3 t h

theorem hminDeg4 : checkMinDegree mesh.verts.length mesh.tris 4 = true := by decide +kernel
theorem hdualTree : checkDualTree mesh.tris dualTree = true := by decide +kernel
theorem h4cap : checkFourCapTet mesh cap0 vmaps = true := by decide +kernel
theorem hFD : checkCapFanData cap0 fan0 = true := by decide +kernel
theorem hfacesDistinct : checkCapFacesDistinct cap0 = true := by decide +kernel
theorem hsharedEdgesInt : checkCapSharedEdgesInt cap0 = true := by decide +kernel

end Durer.Champions.Tet220PureEdge

end
