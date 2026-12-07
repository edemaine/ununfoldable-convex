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

private lemma hOrig_8_p0 : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap nodeU nodeFb capSep2 nodeGuards nodeChildEdges node_varOf clauseDB 9600 150 = true := by decide +kernel
private lemma hOrig_8_p1 : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap nodeU nodeFb capSep2 nodeGuards nodeChildEdges node_varOf clauseDB 9750 150 = true := by decide +kernel
private lemma hOrig_8_p2 : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap nodeU nodeFb capSep2 nodeGuards nodeChildEdges node_varOf clauseDB 9900 150 = true := by decide +kernel
private lemma hOrig_8_p3 : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap nodeU nodeFb capSep2 nodeGuards nodeChildEdges node_varOf clauseDB 10050 150 = true := by decide +kernel
private lemma hOrig_8_p4 : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap nodeU nodeFb capSep2 nodeGuards nodeChildEdges node_varOf clauseDB 10200 150 = true := by decide +kernel
private lemma hOrig_8_p5 : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap nodeU nodeFb capSep2 nodeGuards nodeChildEdges node_varOf clauseDB 10350 150 = true := by decide +kernel
private lemma hOrig_8_p6 : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap nodeU nodeFb capSep2 nodeGuards nodeChildEdges node_varOf clauseDB 10500 150 = true := by decide +kernel
private lemma hOrig_8_p7 : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap nodeU nodeFb capSep2 nodeGuards nodeChildEdges node_varOf clauseDB 10650 150 = true := by decide +kernel

theorem hOrig_8 : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap nodeU nodeFb capSep2 nodeGuards nodeChildEdges node_varOf clauseDB 9600 1200 = true := checkSubOrigRange_append 1050 150 9600 (checkSubOrigRange_append 900 150 9600 (checkSubOrigRange_append 750 150 9600 (checkSubOrigRange_append 600 150 9600 (checkSubOrigRange_append 450 150 9600 (checkSubOrigRange_append 300 150 9600 (checkSubOrigRange_append 150 150 9600 (hOrig_8_p0) hOrig_8_p1) hOrig_8_p2) hOrig_8_p3) hOrig_8_p4) hOrig_8_p5) hOrig_8_p6) hOrig_8_p7

end Durer.Champions.Tet2116LowAngle.L3_sector_3

end
