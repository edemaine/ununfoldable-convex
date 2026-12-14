module

public import Durer.Champions.Tet70Faces78.Weak.Data
public import Durer.Champions.Tet70Faces78.Weak.Clauses

public section

namespace Durer.Champions.Tet70Faces78.Weak

open Durer.AsymptoticCapBridge

set_option maxHeartbeats 1000000

theorem hOrig : checkPolyWeakOrigRange weakC weakNbrs weakVarOf weakCerts weakFlatEdges clauseDB 0 nOrig = true := by decide +kernel

end Durer.Champions.Tet70Faces78.Weak

end
