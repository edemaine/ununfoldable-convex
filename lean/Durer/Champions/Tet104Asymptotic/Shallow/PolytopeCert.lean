module

public import Durer.Polytope
public import Durer.AsymptoticCapBridge
public import Durer.Champions.Tet104Asymptotic.Shallow.MeshData
public import Durer.Champions.Tet104Asymptotic.Shallow.PolyCert0
public import Durer.Champions.Tet104Asymptotic.Shallow.PolyCert1
public import Durer.Champions.Tet104Asymptotic.Shallow.PolyCert2
public import Durer.Champions.Tet104Asymptotic.Shallow.PolyCert3
public import Durer.Champions.Tet104Asymptotic.Shallow.Top.GeomCert
public import Durer.Champions.Tet104Asymptotic.Shallow.Bot0.GeomCert
public import Durer.Champions.Tet104Asymptotic.Shallow.Bot1.GeomCert
public import Durer.Champions.Tet104Asymptotic.Shallow.Bot2.GeomCert

public section

namespace Durer.Champions.Tet104Asymptotic.Shallow

open Durer Durer.Asymptotic Durer.AsymptoticCapBridge

@[expose] noncomputable def shallowAC (k : Fin 4) : AsymptoticCap :=
  match k.val with | 0 => Top.capAC | 1 => Bot0.capAC | 2 => Bot1.capAC | _ => Bot2.capAC

@[expose] def shallowCapC (k : Fin 4) : CapComplex :=
  match k.val with | 0 => Top.capC | 1 => Bot0.capC | 2 => Bot1.capC | _ => Bot2.capC

@[expose] noncomputable def shallowFrames (k : Fin 4) : CapFrame :=
  match k.val with | 0 => CapFrame.vertical | _ => verticalNeg

@[expose] def shallowVmaps (k : Fin 4) : List ℕ :=
  match k.val with | 0 => vmapTop | 1 => vmapBot0 | 2 => vmapBot1 | _ => vmapBot2

theorem hShallowStruct : shallowMesh.checkStructure = true := by decide +kernel

theorem hShallowConv : ∀ t ∈ shallowMesh.tris,
    checkFaceConvexAt shallowMesh.verts (shallowMesh.ptZ t.1) (shallowMesh.ptZ t.2.1) (shallowMesh.ptZ t.2.2) = true := by
  intro t ht
  have hsplit : shallowMesh.tris =
      (shallowMesh.tris.drop 0).take 51 ++ (shallowMesh.tris.drop 51).take 51 ++
      (shallowMesh.tris.drop 102).take 51 ++ (shallowMesh.tris.drop 153).take 51 := by decide
  rw [hsplit] at ht
  simp only [List.mem_append] at ht
  rcases ht with ((h0 | h1) | h2) | h3
  · exact checkFacesConvexSlice_spec shallowMesh _ hShallowConv_0 t h0
  · exact checkFacesConvexSlice_spec shallowMesh _ hShallowConv_1 t h1
  · exact checkFacesConvexSlice_spec shallowMesh _ hShallowConv_2 t h2
  · exact checkFacesConvexSlice_spec shallowMesh _ hShallowConv_3 t h3

theorem hShallowPart4 : checkFourCapPartitionTris shallowMesh.tris shallowCapC shallowVmaps = true := by decide +kernel

theorem hMatchTop : checkIntMeshCapMatch 1 shallowMesh Top.capC vmapTop Top.capPR Top.capZR = true := by decide +kernel
theorem hMatchBot0 : checkIntMeshCapMatch (-1) shallowMesh Bot0.capC vmapBot0 Bot0.capPR Bot0.capZR = true := by decide +kernel
theorem hMatchBot1 : checkIntMeshCapMatch (-1) shallowMesh Bot1.capC vmapBot1 Bot1.capPR Bot1.capZR = true := by decide +kernel
theorem hMatchBot2 : checkIntMeshCapMatch (-1) shallowMesh Bot2.capC vmapBot2 Bot2.capPR Bot2.capZR = true := by decide +kernel

end Durer.Champions.Tet104Asymptotic.Shallow

end
