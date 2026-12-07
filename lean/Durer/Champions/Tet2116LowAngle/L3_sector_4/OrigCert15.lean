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

private lemma hOrig_15_p0 : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap nodeU nodeFb capSep2 nodeGuards nodeChildEdges node_varOf clauseDB 12381 40 = true := by decide +kernel
private lemma hOrig_15_p1 : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap nodeU nodeFb capSep2 nodeGuards nodeChildEdges node_varOf clauseDB 12421 40 = true := by decide +kernel
private lemma hOrig_15_p2 : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap nodeU nodeFb capSep2 nodeGuards nodeChildEdges node_varOf clauseDB 12461 40 = true := by decide +kernel
private lemma hOrig_15_p3 : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap nodeU nodeFb capSep2 nodeGuards nodeChildEdges node_varOf clauseDB 12501 40 = true := by decide +kernel
private lemma hOrig_15_p4 : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap nodeU nodeFb capSep2 nodeGuards nodeChildEdges node_varOf clauseDB 12541 40 = true := by decide +kernel
private lemma hOrig_15_p5 : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap nodeU nodeFb capSep2 nodeGuards nodeChildEdges node_varOf clauseDB 12581 40 = true := by decide +kernel
private lemma hOrig_15_p6 : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap nodeU nodeFb capSep2 nodeGuards nodeChildEdges node_varOf clauseDB 12621 40 = true := by decide +kernel
private lemma hOrig_15_p7 : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap nodeU nodeFb capSep2 nodeGuards nodeChildEdges node_varOf clauseDB 12661 40 = true := by decide +kernel
private lemma hOrig_15_p8 : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap nodeU nodeFb capSep2 nodeGuards nodeChildEdges node_varOf clauseDB 12701 40 = true := by decide +kernel
private lemma hOrig_15_p9 : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap nodeU nodeFb capSep2 nodeGuards nodeChildEdges node_varOf clauseDB 12741 40 = true := by decide +kernel

theorem hOrig_15 : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap nodeU nodeFb capSep2 nodeGuards nodeChildEdges node_varOf clauseDB 12381 400 = true := checkSubOrigRange_append 360 40 12381 (checkSubOrigRange_append 320 40 12381 (checkSubOrigRange_append 280 40 12381 (checkSubOrigRange_append 240 40 12381 (checkSubOrigRange_append 200 40 12381 (checkSubOrigRange_append 160 40 12381 (checkSubOrigRange_append 120 40 12381 (checkSubOrigRange_append 80 40 12381 (checkSubOrigRange_append 40 40 12381 (hOrig_15_p0) hOrig_15_p1) hOrig_15_p2) hOrig_15_p3) hOrig_15_p4) hOrig_15_p5) hOrig_15_p6) hOrig_15_p7) hOrig_15_p8) hOrig_15_p9

end Durer.Champions.Tet2116LowAngle.L3_sector_4

end
