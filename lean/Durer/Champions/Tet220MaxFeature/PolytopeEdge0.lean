module

public import Durer.FeatureSize
public import Durer.Champions.Tet220MaxFeature.Data

public section

namespace Durer.Champions.Tet220MaxFeature

open Durer

theorem hedge0 : checkVertPairsSlice (mesh.verts.take 55) mesh.verts 44909997939897296 2361183241434822606848 = true := by decide +kernel

end Durer.Champions.Tet220MaxFeature

end
