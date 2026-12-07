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

private lemma hOrig_5_p0 : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap nodeU nodeFb capSep2 nodeGuards nodeChildEdges node_varOf clauseDB 6000 150 = true := by decide +kernel
private lemma hOrig_5_p1 : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap nodeU nodeFb capSep2 nodeGuards nodeChildEdges node_varOf clauseDB 6150 150 = true := by decide +kernel
private lemma hOrig_5_p2 : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap nodeU nodeFb capSep2 nodeGuards nodeChildEdges node_varOf clauseDB 6300 150 = true := by decide +kernel
private lemma hOrig_5_p3 : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap nodeU nodeFb capSep2 nodeGuards nodeChildEdges node_varOf clauseDB 6450 150 = true := by decide +kernel
private lemma hOrig_5_p4 : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap nodeU nodeFb capSep2 nodeGuards nodeChildEdges node_varOf clauseDB 6600 150 = true := by decide +kernel
private lemma hOrig_5_p5 : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap nodeU nodeFb capSep2 nodeGuards nodeChildEdges node_varOf clauseDB 6750 150 = true := by decide +kernel
private lemma hOrig_5_p6 : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap nodeU nodeFb capSep2 nodeGuards nodeChildEdges node_varOf clauseDB 6900 150 = true := by decide +kernel
private lemma hOrig_5_p7 : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap nodeU nodeFb capSep2 nodeGuards nodeChildEdges node_varOf clauseDB 7050 150 = true := by decide +kernel

theorem hOrig_5 : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap nodeU nodeFb capSep2 nodeGuards nodeChildEdges node_varOf clauseDB 6000 1200 = true := checkSubOrigRange_append 1050 150 6000 (checkSubOrigRange_append 900 150 6000 (checkSubOrigRange_append 750 150 6000 (checkSubOrigRange_append 600 150 6000 (checkSubOrigRange_append 450 150 6000 (checkSubOrigRange_append 300 150 6000 (checkSubOrigRange_append 150 150 6000 (hOrig_5_p0) hOrig_5_p1) hOrig_5_p2) hOrig_5_p3) hOrig_5_p4) hOrig_5_p5) hOrig_5_p6) hOrig_5_p7

end Durer.Champions.Tet2116LowAngle.L3_sector_4

end
