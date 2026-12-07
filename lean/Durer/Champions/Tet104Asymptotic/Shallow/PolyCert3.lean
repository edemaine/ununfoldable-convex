module

public import Durer.Polytope
public import Durer.Champions.Tet104Asymptotic.Shallow.MeshData

public section

namespace Durer.Champions.Tet104Asymptotic.Shallow

open Durer

theorem hShallowConv_3 : checkFacesConvexSlice shallowMesh.verts ((shallowMesh.tris.drop 153).take 51) = true := by decide +kernel

end Durer.Champions.Tet104Asymptotic.Shallow

end
