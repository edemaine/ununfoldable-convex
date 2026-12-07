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

private lemma hOrig_14_p0 : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap nodeU nodeFb capSep2 nodeGuards nodeChildEdges node_varOf clauseDB 12342 40 = true := by decide +kernel
private lemma hOrig_14_p1 : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap nodeU nodeFb capSep2 nodeGuards nodeChildEdges node_varOf clauseDB 12382 40 = true := by decide +kernel
private lemma hOrig_14_p2 : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap nodeU nodeFb capSep2 nodeGuards nodeChildEdges node_varOf clauseDB 12422 40 = true := by decide +kernel
private lemma hOrig_14_p3 : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap nodeU nodeFb capSep2 nodeGuards nodeChildEdges node_varOf clauseDB 12462 40 = true := by decide +kernel
private lemma hOrig_14_p4 : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap nodeU nodeFb capSep2 nodeGuards nodeChildEdges node_varOf clauseDB 12502 40 = true := by decide +kernel
private lemma hOrig_14_p5 : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap nodeU nodeFb capSep2 nodeGuards nodeChildEdges node_varOf clauseDB 12542 40 = true := by decide +kernel
private lemma hOrig_14_p6 : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap nodeU nodeFb capSep2 nodeGuards nodeChildEdges node_varOf clauseDB 12582 40 = true := by decide +kernel
private lemma hOrig_14_p7 : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap nodeU nodeFb capSep2 nodeGuards nodeChildEdges node_varOf clauseDB 12622 40 = true := by decide +kernel
private lemma hOrig_14_p8 : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap nodeU nodeFb capSep2 nodeGuards nodeChildEdges node_varOf clauseDB 12662 40 = true := by decide +kernel
private lemma hOrig_14_p9 : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap nodeU nodeFb capSep2 nodeGuards nodeChildEdges node_varOf clauseDB 12702 40 = true := by decide +kernel

theorem hOrig_14 : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap nodeU nodeFb capSep2 nodeGuards nodeChildEdges node_varOf clauseDB 12342 400 = true := checkSubOrigRange_append 360 40 12342 (checkSubOrigRange_append 320 40 12342 (checkSubOrigRange_append 280 40 12342 (checkSubOrigRange_append 240 40 12342 (checkSubOrigRange_append 200 40 12342 (checkSubOrigRange_append 160 40 12342 (checkSubOrigRange_append 120 40 12342 (checkSubOrigRange_append 80 40 12342 (checkSubOrigRange_append 40 40 12342 (hOrig_14_p0) hOrig_14_p1) hOrig_14_p2) hOrig_14_p3) hOrig_14_p4) hOrig_14_p5) hOrig_14_p6) hOrig_14_p7) hOrig_14_p8) hOrig_14_p9

end Durer.Champions.Tet2116LowAngle.L3_sector_5

end
