module

public import Durer.Champions.Tet220PureEdge.Data

public section

namespace Durer.Champions.Tet220PureEdge

open Durer Durer.Finite3DCapBridge

theorem hconv1 : checkFacesConvexSlice mesh.verts ((mesh.tris.drop 109).take 109) = true := by decide +kernel

end Durer.Champions.Tet220PureEdge

end
