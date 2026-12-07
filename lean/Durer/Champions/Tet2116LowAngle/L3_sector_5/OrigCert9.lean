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

private lemma hOrig_9_p0 : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap nodeU nodeFb capSep2 nodeGuards nodeChildEdges node_varOf clauseDB 10342 40 = true := by decide +kernel
private lemma hOrig_9_p1 : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap nodeU nodeFb capSep2 nodeGuards nodeChildEdges node_varOf clauseDB 10382 40 = true := by decide +kernel
private lemma hOrig_9_p2 : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap nodeU nodeFb capSep2 nodeGuards nodeChildEdges node_varOf clauseDB 10422 40 = true := by decide +kernel
private lemma hOrig_9_p3 : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap nodeU nodeFb capSep2 nodeGuards nodeChildEdges node_varOf clauseDB 10462 40 = true := by decide +kernel
private lemma hOrig_9_p4 : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap nodeU nodeFb capSep2 nodeGuards nodeChildEdges node_varOf clauseDB 10502 40 = true := by decide +kernel
private lemma hOrig_9_p5 : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap nodeU nodeFb capSep2 nodeGuards nodeChildEdges node_varOf clauseDB 10542 40 = true := by decide +kernel
private lemma hOrig_9_p6 : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap nodeU nodeFb capSep2 nodeGuards nodeChildEdges node_varOf clauseDB 10582 40 = true := by decide +kernel
private lemma hOrig_9_p7 : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap nodeU nodeFb capSep2 nodeGuards nodeChildEdges node_varOf clauseDB 10622 40 = true := by decide +kernel
private lemma hOrig_9_p8 : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap nodeU nodeFb capSep2 nodeGuards nodeChildEdges node_varOf clauseDB 10662 40 = true := by decide +kernel
private lemma hOrig_9_p9 : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap nodeU nodeFb capSep2 nodeGuards nodeChildEdges node_varOf clauseDB 10702 40 = true := by decide +kernel

theorem hOrig_9 : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap nodeU nodeFb capSep2 nodeGuards nodeChildEdges node_varOf clauseDB 10342 400 = true := checkSubOrigRange_append 360 40 10342 (checkSubOrigRange_append 320 40 10342 (checkSubOrigRange_append 280 40 10342 (checkSubOrigRange_append 240 40 10342 (checkSubOrigRange_append 200 40 10342 (checkSubOrigRange_append 160 40 10342 (checkSubOrigRange_append 120 40 10342 (checkSubOrigRange_append 80 40 10342 (checkSubOrigRange_append 40 40 10342 (hOrig_9_p0) hOrig_9_p1) hOrig_9_p2) hOrig_9_p3) hOrig_9_p4) hOrig_9_p5) hOrig_9_p6) hOrig_9_p7) hOrig_9_p8) hOrig_9_p9

end Durer.Champions.Tet2116LowAngle.L3_sector_5

end
