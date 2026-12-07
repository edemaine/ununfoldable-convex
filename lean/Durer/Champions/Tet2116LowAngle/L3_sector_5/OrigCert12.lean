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

private lemma hOrig_12_p0 : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap nodeU nodeFb capSep2 nodeGuards nodeChildEdges node_varOf clauseDB 11542 40 = true := by decide +kernel
private lemma hOrig_12_p1 : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap nodeU nodeFb capSep2 nodeGuards nodeChildEdges node_varOf clauseDB 11582 40 = true := by decide +kernel
private lemma hOrig_12_p2 : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap nodeU nodeFb capSep2 nodeGuards nodeChildEdges node_varOf clauseDB 11622 40 = true := by decide +kernel
private lemma hOrig_12_p3 : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap nodeU nodeFb capSep2 nodeGuards nodeChildEdges node_varOf clauseDB 11662 40 = true := by decide +kernel
private lemma hOrig_12_p4 : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap nodeU nodeFb capSep2 nodeGuards nodeChildEdges node_varOf clauseDB 11702 40 = true := by decide +kernel
private lemma hOrig_12_p5 : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap nodeU nodeFb capSep2 nodeGuards nodeChildEdges node_varOf clauseDB 11742 40 = true := by decide +kernel
private lemma hOrig_12_p6 : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap nodeU nodeFb capSep2 nodeGuards nodeChildEdges node_varOf clauseDB 11782 40 = true := by decide +kernel
private lemma hOrig_12_p7 : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap nodeU nodeFb capSep2 nodeGuards nodeChildEdges node_varOf clauseDB 11822 40 = true := by decide +kernel
private lemma hOrig_12_p8 : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap nodeU nodeFb capSep2 nodeGuards nodeChildEdges node_varOf clauseDB 11862 40 = true := by decide +kernel
private lemma hOrig_12_p9 : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap nodeU nodeFb capSep2 nodeGuards nodeChildEdges node_varOf clauseDB 11902 40 = true := by decide +kernel

theorem hOrig_12 : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap nodeU nodeFb capSep2 nodeGuards nodeChildEdges node_varOf clauseDB 11542 400 = true := checkSubOrigRange_append 360 40 11542 (checkSubOrigRange_append 320 40 11542 (checkSubOrigRange_append 280 40 11542 (checkSubOrigRange_append 240 40 11542 (checkSubOrigRange_append 200 40 11542 (checkSubOrigRange_append 160 40 11542 (checkSubOrigRange_append 120 40 11542 (checkSubOrigRange_append 80 40 11542 (checkSubOrigRange_append 40 40 11542 (hOrig_12_p0) hOrig_12_p1) hOrig_12_p2) hOrig_12_p3) hOrig_12_p4) hOrig_12_p5) hOrig_12_p6) hOrig_12_p7) hOrig_12_p8) hOrig_12_p9

end Durer.Champions.Tet2116LowAngle.L3_sector_5

end
