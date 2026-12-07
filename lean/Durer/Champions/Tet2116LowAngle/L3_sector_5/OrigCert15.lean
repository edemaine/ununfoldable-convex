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

private lemma hOrig_15_p0 : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap nodeU nodeFb capSep2 nodeGuards nodeChildEdges node_varOf clauseDB 12742 40 = true := by decide +kernel
private lemma hOrig_15_p1 : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap nodeU nodeFb capSep2 nodeGuards nodeChildEdges node_varOf clauseDB 12782 40 = true := by decide +kernel
private lemma hOrig_15_p2 : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap nodeU nodeFb capSep2 nodeGuards nodeChildEdges node_varOf clauseDB 12822 40 = true := by decide +kernel
private lemma hOrig_15_p3 : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap nodeU nodeFb capSep2 nodeGuards nodeChildEdges node_varOf clauseDB 12862 40 = true := by decide +kernel
private lemma hOrig_15_p4 : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap nodeU nodeFb capSep2 nodeGuards nodeChildEdges node_varOf clauseDB 12902 40 = true := by decide +kernel
private lemma hOrig_15_p5 : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap nodeU nodeFb capSep2 nodeGuards nodeChildEdges node_varOf clauseDB 12942 40 = true := by decide +kernel
private lemma hOrig_15_p6 : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap nodeU nodeFb capSep2 nodeGuards nodeChildEdges node_varOf clauseDB 12982 40 = true := by decide +kernel
private lemma hOrig_15_p7 : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap nodeU nodeFb capSep2 nodeGuards nodeChildEdges node_varOf clauseDB 13022 40 = true := by decide +kernel
private lemma hOrig_15_p8 : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap nodeU nodeFb capSep2 nodeGuards nodeChildEdges node_varOf clauseDB 13062 40 = true := by decide +kernel
private lemma hOrig_15_p9 : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap nodeU nodeFb capSep2 nodeGuards nodeChildEdges node_varOf clauseDB 13102 40 = true := by decide +kernel

theorem hOrig_15 : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap nodeU nodeFb capSep2 nodeGuards nodeChildEdges node_varOf clauseDB 12742 400 = true := checkSubOrigRange_append 360 40 12742 (checkSubOrigRange_append 320 40 12742 (checkSubOrigRange_append 280 40 12742 (checkSubOrigRange_append 240 40 12742 (checkSubOrigRange_append 200 40 12742 (checkSubOrigRange_append 160 40 12742 (checkSubOrigRange_append 120 40 12742 (checkSubOrigRange_append 80 40 12742 (checkSubOrigRange_append 40 40 12742 (hOrig_15_p0) hOrig_15_p1) hOrig_15_p2) hOrig_15_p3) hOrig_15_p4) hOrig_15_p5) hOrig_15_p6) hOrig_15_p7) hOrig_15_p8) hOrig_15_p9

end Durer.Champions.Tet2116LowAngle.L3_sector_5

end
