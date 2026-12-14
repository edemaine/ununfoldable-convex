module

public import Durer.Champions.Tet70Faces78.Weak.Data

public section

namespace Durer.Champions.Tet70Faces78.Weak

open Durer.AsymptoticCapBridge

set_option maxHeartbeats 1000000

theorem hPathCert_1 :
    ((weakCerts.drop 20).take 17).all (checkWeakPathCert weakC weakPtsI weakDist3I) = true := by decide +kernel

end Durer.Champions.Tet70Faces78.Weak

end
