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

private lemma hOrig_3_p0 : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap nodeU nodeFb capSep2 nodeGuards nodeChildEdges node_varOf clauseDB 3600 150 = true := by decide +kernel
private lemma hOrig_3_p1 : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap nodeU nodeFb capSep2 nodeGuards nodeChildEdges node_varOf clauseDB 3750 150 = true := by decide +kernel
private lemma hOrig_3_p2 : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap nodeU nodeFb capSep2 nodeGuards nodeChildEdges node_varOf clauseDB 3900 150 = true := by decide +kernel
private lemma hOrig_3_p3 : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap nodeU nodeFb capSep2 nodeGuards nodeChildEdges node_varOf clauseDB 4050 150 = true := by decide +kernel
private lemma hOrig_3_p4 : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap nodeU nodeFb capSep2 nodeGuards nodeChildEdges node_varOf clauseDB 4200 150 = true := by decide +kernel
private lemma hOrig_3_p5 : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap nodeU nodeFb capSep2 nodeGuards nodeChildEdges node_varOf clauseDB 4350 150 = true := by decide +kernel
private lemma hOrig_3_p6 : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap nodeU nodeFb capSep2 nodeGuards nodeChildEdges node_varOf clauseDB 4500 150 = true := by decide +kernel
private lemma hOrig_3_p7 : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap nodeU nodeFb capSep2 nodeGuards nodeChildEdges node_varOf clauseDB 4650 150 = true := by decide +kernel

theorem hOrig_3 : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap nodeU nodeFb capSep2 nodeGuards nodeChildEdges node_varOf clauseDB 3600 1200 = true := checkSubOrigRange_append 1050 150 3600 (checkSubOrigRange_append 900 150 3600 (checkSubOrigRange_append 750 150 3600 (checkSubOrigRange_append 600 150 3600 (checkSubOrigRange_append 450 150 3600 (checkSubOrigRange_append 300 150 3600 (checkSubOrigRange_append 150 150 3600 (hOrig_3_p0) hOrig_3_p1) hOrig_3_p2) hOrig_3_p3) hOrig_3_p4) hOrig_3_p5) hOrig_3_p6) hOrig_3_p7

end Durer.Champions.Tet2116LowAngle.L3_sector_5

end
