module

public import Durer.FeatureSize
public import Durer.Champions.Tet220TwinPeak.Data

public section

namespace Durer.Champions.Tet220TwinPeak

open Durer

theorem hfeat2 : checkFeatureSizeSlice mesh.verts ((mesh.tris.drop 218).take 109) 926336713898529563388567880069503262826159877325124512315660672063305037119488 1 124 7761805457032403598226895886375001837 = true := by decide +kernel

end Durer.Champions.Tet220TwinPeak

end
