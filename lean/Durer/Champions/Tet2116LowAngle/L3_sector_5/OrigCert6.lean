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

private lemma hOrig_6_p0 : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap nodeU nodeFb capSep2 nodeGuards nodeChildEdges node_varOf clauseDB 7200 150 = true := by decide +kernel
private lemma hOrig_6_p1 : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap nodeU nodeFb capSep2 nodeGuards nodeChildEdges node_varOf clauseDB 7350 150 = true := by decide +kernel
private lemma hOrig_6_p2 : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap nodeU nodeFb capSep2 nodeGuards nodeChildEdges node_varOf clauseDB 7500 150 = true := by decide +kernel
private lemma hOrig_6_p3 : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap nodeU nodeFb capSep2 nodeGuards nodeChildEdges node_varOf clauseDB 7650 150 = true := by decide +kernel
private lemma hOrig_6_p4 : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap nodeU nodeFb capSep2 nodeGuards nodeChildEdges node_varOf clauseDB 7800 150 = true := by decide +kernel
private lemma hOrig_6_p5 : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap nodeU nodeFb capSep2 nodeGuards nodeChildEdges node_varOf clauseDB 7950 150 = true := by decide +kernel
private lemma hOrig_6_p6 : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap nodeU nodeFb capSep2 nodeGuards nodeChildEdges node_varOf clauseDB 8100 150 = true := by decide +kernel
private lemma hOrig_6_p7 : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap nodeU nodeFb capSep2 nodeGuards nodeChildEdges node_varOf clauseDB 8250 150 = true := by decide +kernel

theorem hOrig_6 : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap nodeU nodeFb capSep2 nodeGuards nodeChildEdges node_varOf clauseDB 7200 1200 = true := checkSubOrigRange_append 1050 150 7200 (checkSubOrigRange_append 900 150 7200 (checkSubOrigRange_append 750 150 7200 (checkSubOrigRange_append 600 150 7200 (checkSubOrigRange_append 450 150 7200 (checkSubOrigRange_append 300 150 7200 (checkSubOrigRange_append 150 150 7200 (hOrig_6_p0) hOrig_6_p1) hOrig_6_p2) hOrig_6_p3) hOrig_6_p4) hOrig_6_p5) hOrig_6_p6) hOrig_6_p7

end Durer.Champions.Tet2116LowAngle.L3_sector_5

end
