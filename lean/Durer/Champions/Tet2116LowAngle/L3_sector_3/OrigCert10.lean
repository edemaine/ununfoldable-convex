module

public import Durer.AsymptoticCapBridge.HierLrat
public import Durer.Champions.Tet2116LowAngle.BaseData
public import Durer.Champions.Tet2116LowAngle.EdgeDefs
public import Durer.Champions.Tet2116LowAngle.L3_sector_3.Meta
public import Durer.Champions.Tet2116LowAngle.L3_sector_3.Clauses

public section

namespace Durer.Champions.Tet2116LowAngle.L3_sector_3

open Durer Durer.Cert Durer.AsymptoticCapBridge Durer.Champions.Tet2116LowAngle

set_option maxRecDepth 4000

private lemma hOrig_10_p0 : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap nodeU nodeFb capSep2 nodeGuards nodeChildEdges node_varOf clauseDB 12000 150 = true := by decide +kernel
private lemma hOrig_10_p1 : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap nodeU nodeFb capSep2 nodeGuards nodeChildEdges node_varOf clauseDB 12150 150 = true := by decide +kernel
private lemma hOrig_10_p2 : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap nodeU nodeFb capSep2 nodeGuards nodeChildEdges node_varOf clauseDB 12300 150 = true := by decide +kernel
private lemma hOrig_10_p3 : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap nodeU nodeFb capSep2 nodeGuards nodeChildEdges node_varOf clauseDB 12450 150 = true := by decide +kernel
private lemma hOrig_10_p4 : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap nodeU nodeFb capSep2 nodeGuards nodeChildEdges node_varOf clauseDB 12600 150 = true := by decide +kernel
private lemma hOrig_10_p5 : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap nodeU nodeFb capSep2 nodeGuards nodeChildEdges node_varOf clauseDB 12750 150 = true := by decide +kernel
private lemma hOrig_10_p6 : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap nodeU nodeFb capSep2 nodeGuards nodeChildEdges node_varOf clauseDB 12900 150 = true := by decide +kernel
private lemma hOrig_10_p7 : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap nodeU nodeFb capSep2 nodeGuards nodeChildEdges node_varOf clauseDB 13050 15 = true := by decide +kernel

theorem hOrig_10 : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap nodeU nodeFb capSep2 nodeGuards nodeChildEdges node_varOf clauseDB 12000 1065 = true := checkSubOrigRange_append 1050 15 12000 (checkSubOrigRange_append 900 150 12000 (checkSubOrigRange_append 750 150 12000 (checkSubOrigRange_append 600 150 12000 (checkSubOrigRange_append 450 150 12000 (checkSubOrigRange_append 300 150 12000 (checkSubOrigRange_append 150 150 12000 (hOrig_10_p0) hOrig_10_p1) hOrig_10_p2) hOrig_10_p3) hOrig_10_p4) hOrig_10_p5) hOrig_10_p6) hOrig_10_p7

end Durer.Champions.Tet2116LowAngle.L3_sector_3

end
