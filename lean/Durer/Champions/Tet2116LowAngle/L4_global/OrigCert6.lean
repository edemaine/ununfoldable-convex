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

private lemma hOrig_6_p0 : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap nodeU nodeFb capSep2 nodeGuards nodeChildEdges node_varOf clauseDB 1214 15 = true := by decide +kernel
private lemma hOrig_6_p1 : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap nodeU nodeFb capSep2 nodeGuards nodeChildEdges node_varOf clauseDB 1229 15 = true := by decide +kernel
private lemma hOrig_6_p2 : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap nodeU nodeFb capSep2 nodeGuards nodeChildEdges node_varOf clauseDB 1244 15 = true := by decide +kernel
private lemma hOrig_6_p3 : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap nodeU nodeFb capSep2 nodeGuards nodeChildEdges node_varOf clauseDB 1259 15 = true := by decide +kernel
private lemma hOrig_6_p4 : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap nodeU nodeFb capSep2 nodeGuards nodeChildEdges node_varOf clauseDB 1274 15 = true := by decide +kernel
private lemma hOrig_6_p5 : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap nodeU nodeFb capSep2 nodeGuards nodeChildEdges node_varOf clauseDB 1289 15 = true := by decide +kernel
private lemma hOrig_6_p6 : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap nodeU nodeFb capSep2 nodeGuards nodeChildEdges node_varOf clauseDB 1304 10 = true := by decide +kernel

theorem hOrig_6 : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap nodeU nodeFb capSep2 nodeGuards nodeChildEdges node_varOf clauseDB 1214 100 = true := checkSubOrigRange_append 90 10 1214 (checkSubOrigRange_append 75 15 1214 (checkSubOrigRange_append 60 15 1214 (checkSubOrigRange_append 45 15 1214 (checkSubOrigRange_append 30 15 1214 (checkSubOrigRange_append 15 15 1214 (hOrig_6_p0) hOrig_6_p1) hOrig_6_p2) hOrig_6_p3) hOrig_6_p4) hOrig_6_p5) hOrig_6_p6

end Durer.Champions.Tet2116LowAngle.L4_global

end
