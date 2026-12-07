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

private lemma hOrig_15_p0 : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap nodeU nodeFb capSep2 nodeGuards nodeChildEdges node_varOf clauseDB 14665 40 = true := by decide +kernel
private lemma hOrig_15_p1 : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap nodeU nodeFb capSep2 nodeGuards nodeChildEdges node_varOf clauseDB 14705 40 = true := by decide +kernel
private lemma hOrig_15_p2 : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap nodeU nodeFb capSep2 nodeGuards nodeChildEdges node_varOf clauseDB 14745 40 = true := by decide +kernel
private lemma hOrig_15_p3 : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap nodeU nodeFb capSep2 nodeGuards nodeChildEdges node_varOf clauseDB 14785 40 = true := by decide +kernel
private lemma hOrig_15_p4 : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap nodeU nodeFb capSep2 nodeGuards nodeChildEdges node_varOf clauseDB 14825 40 = true := by decide +kernel
private lemma hOrig_15_p5 : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap nodeU nodeFb capSep2 nodeGuards nodeChildEdges node_varOf clauseDB 14865 40 = true := by decide +kernel
private lemma hOrig_15_p6 : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap nodeU nodeFb capSep2 nodeGuards nodeChildEdges node_varOf clauseDB 14905 40 = true := by decide +kernel
private lemma hOrig_15_p7 : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap nodeU nodeFb capSep2 nodeGuards nodeChildEdges node_varOf clauseDB 14945 40 = true := by decide +kernel
private lemma hOrig_15_p8 : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap nodeU nodeFb capSep2 nodeGuards nodeChildEdges node_varOf clauseDB 14985 40 = true := by decide +kernel
private lemma hOrig_15_p9 : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap nodeU nodeFb capSep2 nodeGuards nodeChildEdges node_varOf clauseDB 15025 40 = true := by decide +kernel

theorem hOrig_15 : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap nodeU nodeFb capSep2 nodeGuards nodeChildEdges node_varOf clauseDB 14665 400 = true := checkSubOrigRange_append 360 40 14665 (checkSubOrigRange_append 320 40 14665 (checkSubOrigRange_append 280 40 14665 (checkSubOrigRange_append 240 40 14665 (checkSubOrigRange_append 200 40 14665 (checkSubOrigRange_append 160 40 14665 (checkSubOrigRange_append 120 40 14665 (checkSubOrigRange_append 80 40 14665 (checkSubOrigRange_append 40 40 14665 (hOrig_15_p0) hOrig_15_p1) hOrig_15_p2) hOrig_15_p3) hOrig_15_p4) hOrig_15_p5) hOrig_15_p6) hOrig_15_p7) hOrig_15_p8) hOrig_15_p9

end Durer.Champions.Tet2116LowAngle.L3_sector_3

end
