module

public import Durer.AsymptoticCapBridge.HierLrat
public import Durer.Champions.Tet2116LowAngle.BaseData
public import Durer.Champions.Tet2116LowAngle.EdgeDefs
public import Durer.Champions.Tet2116LowAngle.W0_PLUS.Meta
public import Durer.Champions.Tet2116LowAngle.W0_PLUS.Clauses

public section

namespace Durer.Champions.Tet2116LowAngle.W0_PLUS

open Durer Durer.Cert Durer.AsymptoticCapBridge Durer.Champions.Tet2116LowAngle

set_option maxRecDepth 4000

private lemma hOrig_0_p0 : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap nodeU nodeFb capSep2 nodeGuards nodeChildEdges node_varOf clauseDB 0 150 = true := by decide +kernel
private lemma hOrig_0_p1 : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap nodeU nodeFb capSep2 nodeGuards nodeChildEdges node_varOf clauseDB 150 150 = true := by decide +kernel
private lemma hOrig_0_p2 : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap nodeU nodeFb capSep2 nodeGuards nodeChildEdges node_varOf clauseDB 300 150 = true := by decide +kernel
private lemma hOrig_0_p3 : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap nodeU nodeFb capSep2 nodeGuards nodeChildEdges node_varOf clauseDB 450 150 = true := by decide +kernel
private lemma hOrig_0_p4 : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap nodeU nodeFb capSep2 nodeGuards nodeChildEdges node_varOf clauseDB 600 150 = true := by decide +kernel
private lemma hOrig_0_p5 : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap nodeU nodeFb capSep2 nodeGuards nodeChildEdges node_varOf clauseDB 750 150 = true := by decide +kernel
private lemma hOrig_0_p6 : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap nodeU nodeFb capSep2 nodeGuards nodeChildEdges node_varOf clauseDB 900 150 = true := by decide +kernel
private lemma hOrig_0_p7 : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap nodeU nodeFb capSep2 nodeGuards nodeChildEdges node_varOf clauseDB 1050 150 = true := by decide +kernel
private lemma hOrig_0_p8 : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap nodeU nodeFb capSep2 nodeGuards nodeChildEdges node_varOf clauseDB 1200 150 = true := by decide +kernel
private lemma hOrig_0_p9 : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap nodeU nodeFb capSep2 nodeGuards nodeChildEdges node_varOf clauseDB 1350 150 = true := by decide +kernel
private lemma hOrig_0_p10 : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap nodeU nodeFb capSep2 nodeGuards nodeChildEdges node_varOf clauseDB 1500 150 = true := by decide +kernel
private lemma hOrig_0_p11 : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap nodeU nodeFb capSep2 nodeGuards nodeChildEdges node_varOf clauseDB 1650 150 = true := by decide +kernel

theorem hOrig_0 : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap nodeU nodeFb capSep2 nodeGuards nodeChildEdges node_varOf clauseDB 0 1800 = true := checkSubOrigRange_append 1650 150 0 (checkSubOrigRange_append 1500 150 0 (checkSubOrigRange_append 1350 150 0 (checkSubOrigRange_append 1200 150 0 (checkSubOrigRange_append 1050 150 0 (checkSubOrigRange_append 900 150 0 (checkSubOrigRange_append 750 150 0 (checkSubOrigRange_append 600 150 0 (checkSubOrigRange_append 450 150 0 (checkSubOrigRange_append 300 150 0 (checkSubOrigRange_append 150 150 0 (hOrig_0_p0) hOrig_0_p1) hOrig_0_p2) hOrig_0_p3) hOrig_0_p4) hOrig_0_p5) hOrig_0_p6) hOrig_0_p7) hOrig_0_p8) hOrig_0_p9) hOrig_0_p10) hOrig_0_p11

end Durer.Champions.Tet2116LowAngle.W0_PLUS

end
