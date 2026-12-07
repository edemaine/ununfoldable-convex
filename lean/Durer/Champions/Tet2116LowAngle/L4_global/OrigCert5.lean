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

private lemma hOrig_5_p0 : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap nodeU nodeFb capSep2 nodeGuards nodeChildEdges node_varOf clauseDB 1114 15 = true := by decide +kernel
private lemma hOrig_5_p1 : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap nodeU nodeFb capSep2 nodeGuards nodeChildEdges node_varOf clauseDB 1129 15 = true := by decide +kernel
private lemma hOrig_5_p2 : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap nodeU nodeFb capSep2 nodeGuards nodeChildEdges node_varOf clauseDB 1144 15 = true := by decide +kernel
private lemma hOrig_5_p3 : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap nodeU nodeFb capSep2 nodeGuards nodeChildEdges node_varOf clauseDB 1159 15 = true := by decide +kernel
private lemma hOrig_5_p4 : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap nodeU nodeFb capSep2 nodeGuards nodeChildEdges node_varOf clauseDB 1174 15 = true := by decide +kernel
private lemma hOrig_5_p5 : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap nodeU nodeFb capSep2 nodeGuards nodeChildEdges node_varOf clauseDB 1189 15 = true := by decide +kernel
private lemma hOrig_5_p6 : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap nodeU nodeFb capSep2 nodeGuards nodeChildEdges node_varOf clauseDB 1204 10 = true := by decide +kernel

theorem hOrig_5 : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap nodeU nodeFb capSep2 nodeGuards nodeChildEdges node_varOf clauseDB 1114 100 = true := checkSubOrigRange_append 90 10 1114 (checkSubOrigRange_append 75 15 1114 (checkSubOrigRange_append 60 15 1114 (checkSubOrigRange_append 45 15 1114 (checkSubOrigRange_append 30 15 1114 (checkSubOrigRange_append 15 15 1114 (hOrig_5_p0) hOrig_5_p1) hOrig_5_p2) hOrig_5_p3) hOrig_5_p4) hOrig_5_p5) hOrig_5_p6

end Durer.Champions.Tet2116LowAngle.L4_global

end
