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

private lemma hOrig_7_p0 : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap nodeU nodeFb capSep2 nodeGuards nodeChildEdges node_varOf clauseDB 8400 150 = true := by decide +kernel
private lemma hOrig_7_p1 : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap nodeU nodeFb capSep2 nodeGuards nodeChildEdges node_varOf clauseDB 8550 150 = true := by decide +kernel
private lemma hOrig_7_p2 : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap nodeU nodeFb capSep2 nodeGuards nodeChildEdges node_varOf clauseDB 8700 150 = true := by decide +kernel
private lemma hOrig_7_p3 : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap nodeU nodeFb capSep2 nodeGuards nodeChildEdges node_varOf clauseDB 8850 150 = true := by decide +kernel
private lemma hOrig_7_p4 : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap nodeU nodeFb capSep2 nodeGuards nodeChildEdges node_varOf clauseDB 9000 150 = true := by decide +kernel
private lemma hOrig_7_p5 : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap nodeU nodeFb capSep2 nodeGuards nodeChildEdges node_varOf clauseDB 9150 150 = true := by decide +kernel
private lemma hOrig_7_p6 : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap nodeU nodeFb capSep2 nodeGuards nodeChildEdges node_varOf clauseDB 9300 150 = true := by decide +kernel
private lemma hOrig_7_p7 : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap nodeU nodeFb capSep2 nodeGuards nodeChildEdges node_varOf clauseDB 9450 131 = true := by decide +kernel

theorem hOrig_7 : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap nodeU nodeFb capSep2 nodeGuards nodeChildEdges node_varOf clauseDB 8400 1181 = true := checkSubOrigRange_append 1050 131 8400 (checkSubOrigRange_append 900 150 8400 (checkSubOrigRange_append 750 150 8400 (checkSubOrigRange_append 600 150 8400 (checkSubOrigRange_append 450 150 8400 (checkSubOrigRange_append 300 150 8400 (checkSubOrigRange_append 150 150 8400 (hOrig_7_p0) hOrig_7_p1) hOrig_7_p2) hOrig_7_p3) hOrig_7_p4) hOrig_7_p5) hOrig_7_p6) hOrig_7_p7

end Durer.Champions.Tet2116LowAngle.L3_sector_4

end
