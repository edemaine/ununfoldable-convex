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

private lemma hOrig_14_p0 : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap nodeU nodeFb capSep2 nodeGuards nodeChildEdges node_varOf clauseDB 14265 40 = true := by decide +kernel
private lemma hOrig_14_p1 : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap nodeU nodeFb capSep2 nodeGuards nodeChildEdges node_varOf clauseDB 14305 40 = true := by decide +kernel
private lemma hOrig_14_p2 : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap nodeU nodeFb capSep2 nodeGuards nodeChildEdges node_varOf clauseDB 14345 40 = true := by decide +kernel
private lemma hOrig_14_p3 : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap nodeU nodeFb capSep2 nodeGuards nodeChildEdges node_varOf clauseDB 14385 40 = true := by decide +kernel
private lemma hOrig_14_p4 : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap nodeU nodeFb capSep2 nodeGuards nodeChildEdges node_varOf clauseDB 14425 40 = true := by decide +kernel
private lemma hOrig_14_p5 : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap nodeU nodeFb capSep2 nodeGuards nodeChildEdges node_varOf clauseDB 14465 40 = true := by decide +kernel
private lemma hOrig_14_p6 : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap nodeU nodeFb capSep2 nodeGuards nodeChildEdges node_varOf clauseDB 14505 40 = true := by decide +kernel
private lemma hOrig_14_p7 : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap nodeU nodeFb capSep2 nodeGuards nodeChildEdges node_varOf clauseDB 14545 40 = true := by decide +kernel
private lemma hOrig_14_p8 : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap nodeU nodeFb capSep2 nodeGuards nodeChildEdges node_varOf clauseDB 14585 40 = true := by decide +kernel
private lemma hOrig_14_p9 : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap nodeU nodeFb capSep2 nodeGuards nodeChildEdges node_varOf clauseDB 14625 40 = true := by decide +kernel

theorem hOrig_14 : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap nodeU nodeFb capSep2 nodeGuards nodeChildEdges node_varOf clauseDB 14265 400 = true := checkSubOrigRange_append 360 40 14265 (checkSubOrigRange_append 320 40 14265 (checkSubOrigRange_append 280 40 14265 (checkSubOrigRange_append 240 40 14265 (checkSubOrigRange_append 200 40 14265 (checkSubOrigRange_append 160 40 14265 (checkSubOrigRange_append 120 40 14265 (checkSubOrigRange_append 80 40 14265 (checkSubOrigRange_append 40 40 14265 (hOrig_14_p0) hOrig_14_p1) hOrig_14_p2) hOrig_14_p3) hOrig_14_p4) hOrig_14_p5) hOrig_14_p6) hOrig_14_p7) hOrig_14_p8) hOrig_14_p9

end Durer.Champions.Tet2116LowAngle.L3_sector_3

end
