module

public import Durer.Champions.Tet220PureEdge.Data

public section

namespace Durer.Champions.Tet220PureEdge

open Durer Durer.Finite3DCapBridge

theorem hconv2 : checkFacesConvexSlice mesh.verts ((mesh.tris.drop 218).take 109) = true := by decide +kernel

end Durer.Champions.Tet220PureEdge

end
