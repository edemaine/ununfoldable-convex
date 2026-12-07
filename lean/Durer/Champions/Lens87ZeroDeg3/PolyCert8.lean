module

public import Durer.Polytope
public import Durer.Champions.Lens87ZeroDeg3.MeshData

public section

namespace Durer.Champions.Lens87ZeroDeg3

open Durer

theorem hLensConv_8 : checkFacesConvexSlice lensMesh.verts ((lensMesh.tris.drop 136).take 17) = true := by decide +kernel

end Durer.Champions.Lens87ZeroDeg3

end
