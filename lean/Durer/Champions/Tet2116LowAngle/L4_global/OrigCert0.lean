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

private lemma hOrig_0_p0 : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap nodeU nodeFb capSep2 nodeGuards nodeChildEdges node_varOf clauseDB 0 150 = true := by decide +kernel
private lemma hOrig_0_p1 : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap nodeU nodeFb capSep2 nodeGuards nodeChildEdges node_varOf clauseDB 150 150 = true := by decide +kernel
private lemma hOrig_0_p2 : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap nodeU nodeFb capSep2 nodeGuards nodeChildEdges node_varOf clauseDB 300 150 = true := by decide +kernel
private lemma hOrig_0_p3 : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap nodeU nodeFb capSep2 nodeGuards nodeChildEdges node_varOf clauseDB 450 150 = true := by decide +kernel
private lemma hOrig_0_p4 : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap nodeU nodeFb capSep2 nodeGuards nodeChildEdges node_varOf clauseDB 600 114 = true := by decide +kernel

theorem hOrig_0 : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap nodeU nodeFb capSep2 nodeGuards nodeChildEdges node_varOf clauseDB 0 714 = true := checkSubOrigRange_append 600 114 0 (checkSubOrigRange_append 450 150 0 (checkSubOrigRange_append 300 150 0 (checkSubOrigRange_append 150 150 0 (hOrig_0_p0) hOrig_0_p1) hOrig_0_p2) hOrig_0_p3) hOrig_0_p4

end Durer.Champions.Tet2116LowAngle.L4_global

end
