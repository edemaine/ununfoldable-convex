module

public import Durer.AsymptoticCapBridge.HierLrat
public import Durer.Champions.Tet2116LowAngle.BaseData
public import Durer.Champions.Tet2116LowAngle.EdgeDefs
public import Durer.Champions.Tet2116LowAngle.L3_sector_4.Meta
public import Durer.Champions.Tet2116LowAngle.L3_sector_4.Clauses

public section

namespace Durer.Champions.Tet2116LowAngle.L3_sector_4

open Durer Durer.Cert Durer.AsymptoticCapBridge Durer.Champions.Tet2116LowAngle

set_option maxRecDepth 4000

private lemma hOrig_16_p0 : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap nodeU nodeFb capSep2 nodeGuards nodeChildEdges node_varOf clauseDB 12781 40 = true := by decide +kernel
private lemma hOrig_16_p1 : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap nodeU nodeFb capSep2 nodeGuards nodeChildEdges node_varOf clauseDB 12821 40 = true := by decide +kernel
private lemma hOrig_16_p2 : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap nodeU nodeFb capSep2 nodeGuards nodeChildEdges node_varOf clauseDB 12861 18 = true := by decide +kernel

theorem hOrig_16 : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap nodeU nodeFb capSep2 nodeGuards nodeChildEdges node_varOf clauseDB 12781 98 = true := checkSubOrigRange_append 80 18 12781 (checkSubOrigRange_append 40 40 12781 (hOrig_16_p0) hOrig_16_p1) hOrig_16_p2

end Durer.Champions.Tet2116LowAngle.L3_sector_4

end
