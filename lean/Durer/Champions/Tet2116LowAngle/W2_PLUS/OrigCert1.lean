module

public import Durer.AsymptoticCapBridge.HierLrat
public import Durer.Champions.Tet2116LowAngle.BaseData
public import Durer.Champions.Tet2116LowAngle.EdgeDefs
public import Durer.Champions.Tet2116LowAngle.W2_PLUS.Meta
public import Durer.Champions.Tet2116LowAngle.W2_PLUS.Clauses

public section

namespace Durer.Champions.Tet2116LowAngle.W2_PLUS

open Durer Durer.Cert Durer.AsymptoticCapBridge Durer.Champions.Tet2116LowAngle

set_option maxRecDepth 4000

private lemma hOrig_1_p0 : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap nodeU nodeFb capSep2 nodeGuards nodeChildEdges node_varOf clauseDB 1800 150 = true := by decide +kernel
private lemma hOrig_1_p1 : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap nodeU nodeFb capSep2 nodeGuards nodeChildEdges node_varOf clauseDB 1950 150 = true := by decide +kernel
private lemma hOrig_1_p2 : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap nodeU nodeFb capSep2 nodeGuards nodeChildEdges node_varOf clauseDB 2100 150 = true := by decide +kernel
private lemma hOrig_1_p3 : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap nodeU nodeFb capSep2 nodeGuards nodeChildEdges node_varOf clauseDB 2250 150 = true := by decide +kernel
private lemma hOrig_1_p4 : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap nodeU nodeFb capSep2 nodeGuards nodeChildEdges node_varOf clauseDB 2400 150 = true := by decide +kernel
private lemma hOrig_1_p5 : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap nodeU nodeFb capSep2 nodeGuards nodeChildEdges node_varOf clauseDB 2550 150 = true := by decide +kernel
private lemma hOrig_1_p6 : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap nodeU nodeFb capSep2 nodeGuards nodeChildEdges node_varOf clauseDB 2700 150 = true := by decide +kernel
private lemma hOrig_1_p7 : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap nodeU nodeFb capSep2 nodeGuards nodeChildEdges node_varOf clauseDB 2850 150 = true := by decide +kernel
private lemma hOrig_1_p8 : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap nodeU nodeFb capSep2 nodeGuards nodeChildEdges node_varOf clauseDB 3000 150 = true := by decide +kernel
private lemma hOrig_1_p9 : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap nodeU nodeFb capSep2 nodeGuards nodeChildEdges node_varOf clauseDB 3150 150 = true := by decide +kernel
private lemma hOrig_1_p10 : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap nodeU nodeFb capSep2 nodeGuards nodeChildEdges node_varOf clauseDB 3300 142 = true := by decide +kernel

theorem hOrig_1 : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap nodeU nodeFb capSep2 nodeGuards nodeChildEdges node_varOf clauseDB 1800 1642 = true := checkSubOrigRange_append 1500 142 1800 (checkSubOrigRange_append 1350 150 1800 (checkSubOrigRange_append 1200 150 1800 (checkSubOrigRange_append 1050 150 1800 (checkSubOrigRange_append 900 150 1800 (checkSubOrigRange_append 750 150 1800 (checkSubOrigRange_append 600 150 1800 (checkSubOrigRange_append 450 150 1800 (checkSubOrigRange_append 300 150 1800 (checkSubOrigRange_append 150 150 1800 (hOrig_1_p0) hOrig_1_p1) hOrig_1_p2) hOrig_1_p3) hOrig_1_p4) hOrig_1_p5) hOrig_1_p6) hOrig_1_p7) hOrig_1_p8) hOrig_1_p9) hOrig_1_p10

end Durer.Champions.Tet2116LowAngle.W2_PLUS

end
