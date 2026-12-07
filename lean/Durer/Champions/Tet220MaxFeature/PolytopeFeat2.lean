module

public import Durer.FeatureSize
public import Durer.Champions.Tet220MaxFeature.Data

public section

namespace Durer.Champions.Tet220MaxFeature

open Durer

theorem hfeat2 : checkFeatureSizeSlice mesh.verts ((mesh.tris.drop 218).take 109) 2361183241434822606848 1 1467 33123387 = true := by decide +kernel

end Durer.Champions.Tet220MaxFeature

end
