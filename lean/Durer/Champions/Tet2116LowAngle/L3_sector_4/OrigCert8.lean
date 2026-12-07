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

private lemma hOrig_8_p0 : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap nodeU nodeFb capSep2 nodeGuards nodeChildEdges node_varOf clauseDB 9581 40 = true := by decide +kernel
private lemma hOrig_8_p1 : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap nodeU nodeFb capSep2 nodeGuards nodeChildEdges node_varOf clauseDB 9621 40 = true := by decide +kernel
private lemma hOrig_8_p2 : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap nodeU nodeFb capSep2 nodeGuards nodeChildEdges node_varOf clauseDB 9661 40 = true := by decide +kernel
private lemma hOrig_8_p3 : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap nodeU nodeFb capSep2 nodeGuards nodeChildEdges node_varOf clauseDB 9701 40 = true := by decide +kernel
private lemma hOrig_8_p4 : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap nodeU nodeFb capSep2 nodeGuards nodeChildEdges node_varOf clauseDB 9741 40 = true := by decide +kernel
private lemma hOrig_8_p5 : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap nodeU nodeFb capSep2 nodeGuards nodeChildEdges node_varOf clauseDB 9781 40 = true := by decide +kernel
private lemma hOrig_8_p6 : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap nodeU nodeFb capSep2 nodeGuards nodeChildEdges node_varOf clauseDB 9821 40 = true := by decide +kernel
private lemma hOrig_8_p7 : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap nodeU nodeFb capSep2 nodeGuards nodeChildEdges node_varOf clauseDB 9861 40 = true := by decide +kernel
private lemma hOrig_8_p8 : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap nodeU nodeFb capSep2 nodeGuards nodeChildEdges node_varOf clauseDB 9901 40 = true := by decide +kernel
private lemma hOrig_8_p9 : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap nodeU nodeFb capSep2 nodeGuards nodeChildEdges node_varOf clauseDB 9941 40 = true := by decide +kernel

theorem hOrig_8 : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap nodeU nodeFb capSep2 nodeGuards nodeChildEdges node_varOf clauseDB 9581 400 = true := checkSubOrigRange_append 360 40 9581 (checkSubOrigRange_append 320 40 9581 (checkSubOrigRange_append 280 40 9581 (checkSubOrigRange_append 240 40 9581 (checkSubOrigRange_append 200 40 9581 (checkSubOrigRange_append 160 40 9581 (checkSubOrigRange_append 120 40 9581 (checkSubOrigRange_append 80 40 9581 (checkSubOrigRange_append 40 40 9581 (hOrig_8_p0) hOrig_8_p1) hOrig_8_p2) hOrig_8_p3) hOrig_8_p4) hOrig_8_p5) hOrig_8_p6) hOrig_8_p7) hOrig_8_p8) hOrig_8_p9

end Durer.Champions.Tet2116LowAngle.L3_sector_4

end
