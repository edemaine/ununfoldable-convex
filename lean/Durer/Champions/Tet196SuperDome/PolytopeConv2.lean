module

public import Durer.Champions.Tet196SuperDome.Data

public section

namespace Durer.Champions.Tet196SuperDome

open Durer Durer.Finite3DCapBridge

theorem hconv2 : checkFacesConvexSlice mesh.verts ((mesh.tris.drop 98).take 49) = true := by decide +kernel

end Durer.Champions.Tet196SuperDome

end
