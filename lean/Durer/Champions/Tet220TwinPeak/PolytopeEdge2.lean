module

public import Durer.FeatureSize
public import Durer.Champions.Tet220TwinPeak.Data

public section

namespace Durer.Champions.Tet220TwinPeak

open Durer

theorem hedge2 : checkVertPairsSlice ((mesh.verts.drop 110).take 55) mesh.verts 130489389365543565618769170110022190595275303462038820564624812136989181139 926336713898529563388567880069503262826159877325124512315660672063305037119488 = true := by decide +kernel

end Durer.Champions.Tet220TwinPeak

end
