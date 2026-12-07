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

private lemma hOrig_3_p0 : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap nodeU nodeFb capSep2 nodeGuards nodeChildEdges node_varOf clauseDB 914 15 = true := by decide +kernel
private lemma hOrig_3_p1 : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap nodeU nodeFb capSep2 nodeGuards nodeChildEdges node_varOf clauseDB 929 15 = true := by decide +kernel
private lemma hOrig_3_p2 : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap nodeU nodeFb capSep2 nodeGuards nodeChildEdges node_varOf clauseDB 944 15 = true := by decide +kernel
private lemma hOrig_3_p3 : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap nodeU nodeFb capSep2 nodeGuards nodeChildEdges node_varOf clauseDB 959 15 = true := by decide +kernel
private lemma hOrig_3_p4 : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap nodeU nodeFb capSep2 nodeGuards nodeChildEdges node_varOf clauseDB 974 15 = true := by decide +kernel
private lemma hOrig_3_p5 : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap nodeU nodeFb capSep2 nodeGuards nodeChildEdges node_varOf clauseDB 989 15 = true := by decide +kernel
private lemma hOrig_3_p6 : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap nodeU nodeFb capSep2 nodeGuards nodeChildEdges node_varOf clauseDB 1004 10 = true := by decide +kernel

theorem hOrig_3 : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap nodeU nodeFb capSep2 nodeGuards nodeChildEdges node_varOf clauseDB 914 100 = true := checkSubOrigRange_append 90 10 914 (checkSubOrigRange_append 75 15 914 (checkSubOrigRange_append 60 15 914 (checkSubOrigRange_append 45 15 914 (checkSubOrigRange_append 30 15 914 (checkSubOrigRange_append 15 15 914 (hOrig_3_p0) hOrig_3_p1) hOrig_3_p2) hOrig_3_p3) hOrig_3_p4) hOrig_3_p5) hOrig_3_p6

end Durer.Champions.Tet2116LowAngle.L4_global

end
