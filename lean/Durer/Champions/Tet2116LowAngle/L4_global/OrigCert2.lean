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

private lemma hOrig_2_p0 : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap nodeU nodeFb capSep2 nodeGuards nodeChildEdges node_varOf clauseDB 814 15 = true := by decide +kernel
private lemma hOrig_2_p1 : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap nodeU nodeFb capSep2 nodeGuards nodeChildEdges node_varOf clauseDB 829 15 = true := by decide +kernel
private lemma hOrig_2_p2 : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap nodeU nodeFb capSep2 nodeGuards nodeChildEdges node_varOf clauseDB 844 15 = true := by decide +kernel
private lemma hOrig_2_p3 : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap nodeU nodeFb capSep2 nodeGuards nodeChildEdges node_varOf clauseDB 859 15 = true := by decide +kernel
private lemma hOrig_2_p4 : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap nodeU nodeFb capSep2 nodeGuards nodeChildEdges node_varOf clauseDB 874 15 = true := by decide +kernel
private lemma hOrig_2_p5 : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap nodeU nodeFb capSep2 nodeGuards nodeChildEdges node_varOf clauseDB 889 15 = true := by decide +kernel
private lemma hOrig_2_p6 : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap nodeU nodeFb capSep2 nodeGuards nodeChildEdges node_varOf clauseDB 904 10 = true := by decide +kernel

theorem hOrig_2 : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap nodeU nodeFb capSep2 nodeGuards nodeChildEdges node_varOf clauseDB 814 100 = true := checkSubOrigRange_append 90 10 814 (checkSubOrigRange_append 75 15 814 (checkSubOrigRange_append 60 15 814 (checkSubOrigRange_append 45 15 814 (checkSubOrigRange_append 30 15 814 (checkSubOrigRange_append 15 15 814 (hOrig_2_p0) hOrig_2_p1) hOrig_2_p2) hOrig_2_p3) hOrig_2_p4) hOrig_2_p5) hOrig_2_p6

end Durer.Champions.Tet2116LowAngle.L4_global

end
