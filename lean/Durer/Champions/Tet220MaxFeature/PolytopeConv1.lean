module

public import Durer.Champions.Tet220MaxFeature.Data

public section

namespace Durer.Champions.Tet220MaxFeature

open Durer Durer.Finite3DCapBridge

theorem hconv1 : checkFacesConvexSlice mesh.verts ((mesh.tris.drop 109).take 109) = true := by decide +kernel

end Durer.Champions.Tet220MaxFeature

end
