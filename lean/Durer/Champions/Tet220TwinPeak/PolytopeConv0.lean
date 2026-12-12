module

public import Durer.Champions.Tet220TwinPeak.Data

public section

namespace Durer.Champions.Tet220TwinPeak

open Durer Durer.Finite3DCapBridge

theorem hconv0 : checkFacesConvexSlice mesh.verts (mesh.tris.take 109) = true := by decide +kernel

end Durer.Champions.Tet220TwinPeak

end
