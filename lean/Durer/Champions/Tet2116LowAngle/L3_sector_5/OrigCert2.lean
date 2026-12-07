module

public import Durer.AsymptoticCapBridge.HierLrat
public import Durer.Champions.Tet2116LowAngle.BaseData
public import Durer.Champions.Tet2116LowAngle.EdgeDefs
public import Durer.Champions.Tet2116LowAngle.L3_sector_5.Meta
public import Durer.Champions.Tet2116LowAngle.L3_sector_5.Clauses

public section

namespace Durer.Champions.Tet2116LowAngle.L3_sector_5

open Durer Durer.Cert Durer.AsymptoticCapBridge Durer.Champions.Tet2116LowAngle

set_option maxRecDepth 4000

private lemma hOrig_2_p0 : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap nodeU nodeFb capSep2 nodeGuards nodeChildEdges node_varOf clauseDB 2400 150 = true := by decide +kernel
private lemma hOrig_2_p1 : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap nodeU nodeFb capSep2 nodeGuards nodeChildEdges node_varOf clauseDB 2550 150 = true := by decide +kernel
private lemma hOrig_2_p2 : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap nodeU nodeFb capSep2 nodeGuards nodeChildEdges node_varOf clauseDB 2700 150 = true := by decide +kernel
private lemma hOrig_2_p3 : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap nodeU nodeFb capSep2 nodeGuards nodeChildEdges node_varOf clauseDB 2850 150 = true := by decide +kernel
private lemma hOrig_2_p4 : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap nodeU nodeFb capSep2 nodeGuards nodeChildEdges node_varOf clauseDB 3000 150 = true := by decide +kernel
private lemma hOrig_2_p5 : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap nodeU nodeFb capSep2 nodeGuards nodeChildEdges node_varOf clauseDB 3150 150 = true := by decide +kernel
private lemma hOrig_2_p6 : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap nodeU nodeFb capSep2 nodeGuards nodeChildEdges node_varOf clauseDB 3300 150 = true := by decide +kernel
private lemma hOrig_2_p7 : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap nodeU nodeFb capSep2 nodeGuards nodeChildEdges node_varOf clauseDB 3450 150 = true := by decide +kernel

theorem hOrig_2 : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap nodeU nodeFb capSep2 nodeGuards nodeChildEdges node_varOf clauseDB 2400 1200 = true := checkSubOrigRange_append 1050 150 2400 (checkSubOrigRange_append 900 150 2400 (checkSubOrigRange_append 750 150 2400 (checkSubOrigRange_append 600 150 2400 (checkSubOrigRange_append 450 150 2400 (checkSubOrigRange_append 300 150 2400 (checkSubOrigRange_append 150 150 2400 (hOrig_2_p0) hOrig_2_p1) hOrig_2_p2) hOrig_2_p3) hOrig_2_p4) hOrig_2_p5) hOrig_2_p6) hOrig_2_p7

end Durer.Champions.Tet2116LowAngle.L3_sector_5

end
