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

private lemma hOrig_11_p0 : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap nodeU nodeFb capSep2 nodeGuards nodeChildEdges node_varOf clauseDB 11142 40 = true := by decide +kernel
private lemma hOrig_11_p1 : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap nodeU nodeFb capSep2 nodeGuards nodeChildEdges node_varOf clauseDB 11182 40 = true := by decide +kernel
private lemma hOrig_11_p2 : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap nodeU nodeFb capSep2 nodeGuards nodeChildEdges node_varOf clauseDB 11222 40 = true := by decide +kernel
private lemma hOrig_11_p3 : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap nodeU nodeFb capSep2 nodeGuards nodeChildEdges node_varOf clauseDB 11262 40 = true := by decide +kernel
private lemma hOrig_11_p4 : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap nodeU nodeFb capSep2 nodeGuards nodeChildEdges node_varOf clauseDB 11302 40 = true := by decide +kernel
private lemma hOrig_11_p5 : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap nodeU nodeFb capSep2 nodeGuards nodeChildEdges node_varOf clauseDB 11342 40 = true := by decide +kernel
private lemma hOrig_11_p6 : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap nodeU nodeFb capSep2 nodeGuards nodeChildEdges node_varOf clauseDB 11382 40 = true := by decide +kernel
private lemma hOrig_11_p7 : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap nodeU nodeFb capSep2 nodeGuards nodeChildEdges node_varOf clauseDB 11422 40 = true := by decide +kernel
private lemma hOrig_11_p8 : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap nodeU nodeFb capSep2 nodeGuards nodeChildEdges node_varOf clauseDB 11462 40 = true := by decide +kernel
private lemma hOrig_11_p9 : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap nodeU nodeFb capSep2 nodeGuards nodeChildEdges node_varOf clauseDB 11502 40 = true := by decide +kernel

theorem hOrig_11 : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap nodeU nodeFb capSep2 nodeGuards nodeChildEdges node_varOf clauseDB 11142 400 = true := checkSubOrigRange_append 360 40 11142 (checkSubOrigRange_append 320 40 11142 (checkSubOrigRange_append 280 40 11142 (checkSubOrigRange_append 240 40 11142 (checkSubOrigRange_append 200 40 11142 (checkSubOrigRange_append 160 40 11142 (checkSubOrigRange_append 120 40 11142 (checkSubOrigRange_append 80 40 11142 (checkSubOrigRange_append 40 40 11142 (hOrig_11_p0) hOrig_11_p1) hOrig_11_p2) hOrig_11_p3) hOrig_11_p4) hOrig_11_p5) hOrig_11_p6) hOrig_11_p7) hOrig_11_p8) hOrig_11_p9

end Durer.Champions.Tet2116LowAngle.L3_sector_5

end
