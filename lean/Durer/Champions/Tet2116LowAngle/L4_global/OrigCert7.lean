module

public import Durer.AsymptoticCapBridge.HierLrat
public import Durer.Champions.Tet2116LowAngle.BaseData
public import Durer.Champions.Tet2116LowAngle.EdgeDefs
public import Durer.Champions.Tet2116LowAngle.L4_global.Meta
public import Durer.Champions.Tet2116LowAngle.L4_global.Clauses

public section

namespace Durer.Champions.Tet2116LowAngle.L4_global

open Durer Durer.Cert Durer.AsymptoticCapBridge Durer.Champions.Tet2116LowAngle

set_option maxRecDepth 4000

private lemma hOrig_7_p0 : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap nodeU nodeFb capSep2 nodeGuards nodeChildEdges node_varOf clauseDB 1314 15 = true := by decide +kernel
private lemma hOrig_7_p1 : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap nodeU nodeFb capSep2 nodeGuards nodeChildEdges node_varOf clauseDB 1329 13 = true := by decide +kernel

theorem hOrig_7 : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap nodeU nodeFb capSep2 nodeGuards nodeChildEdges node_varOf clauseDB 1314 28 = true := checkSubOrigRange_append 15 13 1314 (hOrig_7_p0) hOrig_7_p1

end Durer.Champions.Tet2116LowAngle.L4_global

end
