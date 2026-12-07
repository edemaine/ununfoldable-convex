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

private lemma hOrig_10_p0 : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap nodeU nodeFb capSep2 nodeGuards nodeChildEdges node_varOf clauseDB 10381 40 = true := by decide +kernel
private lemma hOrig_10_p1 : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap nodeU nodeFb capSep2 nodeGuards nodeChildEdges node_varOf clauseDB 10421 40 = true := by decide +kernel
private lemma hOrig_10_p2 : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap nodeU nodeFb capSep2 nodeGuards nodeChildEdges node_varOf clauseDB 10461 40 = true := by decide +kernel
private lemma hOrig_10_p3 : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap nodeU nodeFb capSep2 nodeGuards nodeChildEdges node_varOf clauseDB 10501 40 = true := by decide +kernel
private lemma hOrig_10_p4 : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap nodeU nodeFb capSep2 nodeGuards nodeChildEdges node_varOf clauseDB 10541 40 = true := by decide +kernel
private lemma hOrig_10_p5 : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap nodeU nodeFb capSep2 nodeGuards nodeChildEdges node_varOf clauseDB 10581 40 = true := by decide +kernel
private lemma hOrig_10_p6 : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap nodeU nodeFb capSep2 nodeGuards nodeChildEdges node_varOf clauseDB 10621 40 = true := by decide +kernel
private lemma hOrig_10_p7 : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap nodeU nodeFb capSep2 nodeGuards nodeChildEdges node_varOf clauseDB 10661 40 = true := by decide +kernel
private lemma hOrig_10_p8 : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap nodeU nodeFb capSep2 nodeGuards nodeChildEdges node_varOf clauseDB 10701 40 = true := by decide +kernel
private lemma hOrig_10_p9 : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap nodeU nodeFb capSep2 nodeGuards nodeChildEdges node_varOf clauseDB 10741 40 = true := by decide +kernel

theorem hOrig_10 : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap nodeU nodeFb capSep2 nodeGuards nodeChildEdges node_varOf clauseDB 10381 400 = true := checkSubOrigRange_append 360 40 10381 (checkSubOrigRange_append 320 40 10381 (checkSubOrigRange_append 280 40 10381 (checkSubOrigRange_append 240 40 10381 (checkSubOrigRange_append 200 40 10381 (checkSubOrigRange_append 160 40 10381 (checkSubOrigRange_append 120 40 10381 (checkSubOrigRange_append 80 40 10381 (checkSubOrigRange_append 40 40 10381 (hOrig_10_p0) hOrig_10_p1) hOrig_10_p2) hOrig_10_p3) hOrig_10_p4) hOrig_10_p5) hOrig_10_p6) hOrig_10_p7) hOrig_10_p8) hOrig_10_p9

end Durer.Champions.Tet2116LowAngle.L3_sector_4

end
