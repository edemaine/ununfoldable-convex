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

private lemma hOrig_9_p0 : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap nodeU nodeFb capSep2 nodeGuards nodeChildEdges node_varOf clauseDB 9981 40 = true := by decide +kernel
private lemma hOrig_9_p1 : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap nodeU nodeFb capSep2 nodeGuards nodeChildEdges node_varOf clauseDB 10021 40 = true := by decide +kernel
private lemma hOrig_9_p2 : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap nodeU nodeFb capSep2 nodeGuards nodeChildEdges node_varOf clauseDB 10061 40 = true := by decide +kernel
private lemma hOrig_9_p3 : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap nodeU nodeFb capSep2 nodeGuards nodeChildEdges node_varOf clauseDB 10101 40 = true := by decide +kernel
private lemma hOrig_9_p4 : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap nodeU nodeFb capSep2 nodeGuards nodeChildEdges node_varOf clauseDB 10141 40 = true := by decide +kernel
private lemma hOrig_9_p5 : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap nodeU nodeFb capSep2 nodeGuards nodeChildEdges node_varOf clauseDB 10181 40 = true := by decide +kernel
private lemma hOrig_9_p6 : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap nodeU nodeFb capSep2 nodeGuards nodeChildEdges node_varOf clauseDB 10221 40 = true := by decide +kernel
private lemma hOrig_9_p7 : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap nodeU nodeFb capSep2 nodeGuards nodeChildEdges node_varOf clauseDB 10261 40 = true := by decide +kernel
private lemma hOrig_9_p8 : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap nodeU nodeFb capSep2 nodeGuards nodeChildEdges node_varOf clauseDB 10301 40 = true := by decide +kernel
private lemma hOrig_9_p9 : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap nodeU nodeFb capSep2 nodeGuards nodeChildEdges node_varOf clauseDB 10341 40 = true := by decide +kernel

theorem hOrig_9 : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap nodeU nodeFb capSep2 nodeGuards nodeChildEdges node_varOf clauseDB 9981 400 = true := checkSubOrigRange_append 360 40 9981 (checkSubOrigRange_append 320 40 9981 (checkSubOrigRange_append 280 40 9981 (checkSubOrigRange_append 240 40 9981 (checkSubOrigRange_append 200 40 9981 (checkSubOrigRange_append 160 40 9981 (checkSubOrigRange_append 120 40 9981 (checkSubOrigRange_append 80 40 9981 (checkSubOrigRange_append 40 40 9981 (hOrig_9_p0) hOrig_9_p1) hOrig_9_p2) hOrig_9_p3) hOrig_9_p4) hOrig_9_p5) hOrig_9_p6) hOrig_9_p7) hOrig_9_p8) hOrig_9_p9

end Durer.Champions.Tet2116LowAngle.L3_sector_4

end
