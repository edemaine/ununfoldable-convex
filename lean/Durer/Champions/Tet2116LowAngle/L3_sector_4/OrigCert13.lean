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

private lemma hOrig_13_p0 : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap nodeU nodeFb capSep2 nodeGuards nodeChildEdges node_varOf clauseDB 11581 40 = true := by decide +kernel
private lemma hOrig_13_p1 : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap nodeU nodeFb capSep2 nodeGuards nodeChildEdges node_varOf clauseDB 11621 40 = true := by decide +kernel
private lemma hOrig_13_p2 : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap nodeU nodeFb capSep2 nodeGuards nodeChildEdges node_varOf clauseDB 11661 40 = true := by decide +kernel
private lemma hOrig_13_p3 : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap nodeU nodeFb capSep2 nodeGuards nodeChildEdges node_varOf clauseDB 11701 40 = true := by decide +kernel
private lemma hOrig_13_p4 : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap nodeU nodeFb capSep2 nodeGuards nodeChildEdges node_varOf clauseDB 11741 40 = true := by decide +kernel
private lemma hOrig_13_p5 : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap nodeU nodeFb capSep2 nodeGuards nodeChildEdges node_varOf clauseDB 11781 40 = true := by decide +kernel
private lemma hOrig_13_p6 : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap nodeU nodeFb capSep2 nodeGuards nodeChildEdges node_varOf clauseDB 11821 40 = true := by decide +kernel
private lemma hOrig_13_p7 : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap nodeU nodeFb capSep2 nodeGuards nodeChildEdges node_varOf clauseDB 11861 40 = true := by decide +kernel
private lemma hOrig_13_p8 : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap nodeU nodeFb capSep2 nodeGuards nodeChildEdges node_varOf clauseDB 11901 40 = true := by decide +kernel
private lemma hOrig_13_p9 : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap nodeU nodeFb capSep2 nodeGuards nodeChildEdges node_varOf clauseDB 11941 40 = true := by decide +kernel

theorem hOrig_13 : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap nodeU nodeFb capSep2 nodeGuards nodeChildEdges node_varOf clauseDB 11581 400 = true := checkSubOrigRange_append 360 40 11581 (checkSubOrigRange_append 320 40 11581 (checkSubOrigRange_append 280 40 11581 (checkSubOrigRange_append 240 40 11581 (checkSubOrigRange_append 200 40 11581 (checkSubOrigRange_append 160 40 11581 (checkSubOrigRange_append 120 40 11581 (checkSubOrigRange_append 80 40 11581 (checkSubOrigRange_append 40 40 11581 (hOrig_13_p0) hOrig_13_p1) hOrig_13_p2) hOrig_13_p3) hOrig_13_p4) hOrig_13_p5) hOrig_13_p6) hOrig_13_p7) hOrig_13_p8) hOrig_13_p9

end Durer.Champions.Tet2116LowAngle.L3_sector_4

end
