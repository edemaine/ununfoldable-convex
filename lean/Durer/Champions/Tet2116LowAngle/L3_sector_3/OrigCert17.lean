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

private lemma hOrig_17_p0 : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap nodeU nodeFb capSep2 nodeGuards nodeChildEdges node_varOf clauseDB 15465 40 = true := by decide +kernel
private lemma hOrig_17_p1 : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap nodeU nodeFb capSep2 nodeGuards nodeChildEdges node_varOf clauseDB 15505 40 = true := by decide +kernel
private lemma hOrig_17_p2 : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap nodeU nodeFb capSep2 nodeGuards nodeChildEdges node_varOf clauseDB 15545 40 = true := by decide +kernel
private lemma hOrig_17_p3 : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap nodeU nodeFb capSep2 nodeGuards nodeChildEdges node_varOf clauseDB 15585 40 = true := by decide +kernel
private lemma hOrig_17_p4 : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap nodeU nodeFb capSep2 nodeGuards nodeChildEdges node_varOf clauseDB 15625 40 = true := by decide +kernel
private lemma hOrig_17_p5 : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap nodeU nodeFb capSep2 nodeGuards nodeChildEdges node_varOf clauseDB 15665 40 = true := by decide +kernel
private lemma hOrig_17_p6 : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap nodeU nodeFb capSep2 nodeGuards nodeChildEdges node_varOf clauseDB 15705 40 = true := by decide +kernel
private lemma hOrig_17_p7 : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap nodeU nodeFb capSep2 nodeGuards nodeChildEdges node_varOf clauseDB 15745 40 = true := by decide +kernel
private lemma hOrig_17_p8 : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap nodeU nodeFb capSep2 nodeGuards nodeChildEdges node_varOf clauseDB 15785 40 = true := by decide +kernel
private lemma hOrig_17_p9 : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap nodeU nodeFb capSep2 nodeGuards nodeChildEdges node_varOf clauseDB 15825 40 = true := by decide +kernel

theorem hOrig_17 : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap nodeU nodeFb capSep2 nodeGuards nodeChildEdges node_varOf clauseDB 15465 400 = true := checkSubOrigRange_append 360 40 15465 (checkSubOrigRange_append 320 40 15465 (checkSubOrigRange_append 280 40 15465 (checkSubOrigRange_append 240 40 15465 (checkSubOrigRange_append 200 40 15465 (checkSubOrigRange_append 160 40 15465 (checkSubOrigRange_append 120 40 15465 (checkSubOrigRange_append 80 40 15465 (checkSubOrigRange_append 40 40 15465 (hOrig_17_p0) hOrig_17_p1) hOrig_17_p2) hOrig_17_p3) hOrig_17_p4) hOrig_17_p5) hOrig_17_p6) hOrig_17_p7) hOrig_17_p8) hOrig_17_p9

end Durer.Champions.Tet2116LowAngle.L3_sector_3

end
