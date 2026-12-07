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

private lemma hOrig_1_p0 : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap nodeU nodeFb capSep2 nodeGuards nodeChildEdges node_varOf clauseDB 714 15 = true := by decide +kernel
private lemma hOrig_1_p1 : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap nodeU nodeFb capSep2 nodeGuards nodeChildEdges node_varOf clauseDB 729 15 = true := by decide +kernel
private lemma hOrig_1_p2 : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap nodeU nodeFb capSep2 nodeGuards nodeChildEdges node_varOf clauseDB 744 15 = true := by decide +kernel
private lemma hOrig_1_p3 : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap nodeU nodeFb capSep2 nodeGuards nodeChildEdges node_varOf clauseDB 759 15 = true := by decide +kernel
private lemma hOrig_1_p4 : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap nodeU nodeFb capSep2 nodeGuards nodeChildEdges node_varOf clauseDB 774 15 = true := by decide +kernel
private lemma hOrig_1_p5 : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap nodeU nodeFb capSep2 nodeGuards nodeChildEdges node_varOf clauseDB 789 15 = true := by decide +kernel
private lemma hOrig_1_p6 : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap nodeU nodeFb capSep2 nodeGuards nodeChildEdges node_varOf clauseDB 804 10 = true := by decide +kernel

theorem hOrig_1 : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap nodeU nodeFb capSep2 nodeGuards nodeChildEdges node_varOf clauseDB 714 100 = true := checkSubOrigRange_append 90 10 714 (checkSubOrigRange_append 75 15 714 (checkSubOrigRange_append 60 15 714 (checkSubOrigRange_append 45 15 714 (checkSubOrigRange_append 30 15 714 (checkSubOrigRange_append 15 15 714 (hOrig_1_p0) hOrig_1_p1) hOrig_1_p2) hOrig_1_p3) hOrig_1_p4) hOrig_1_p5) hOrig_1_p6

end Durer.Champions.Tet2116LowAngle.L4_global

end
