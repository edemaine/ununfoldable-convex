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

private lemma hOrig_16_p0 : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap nodeU nodeFb capSep2 nodeGuards nodeChildEdges node_varOf clauseDB 13142 40 = true := by decide +kernel
private lemma hOrig_16_p1 : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap nodeU nodeFb capSep2 nodeGuards nodeChildEdges node_varOf clauseDB 13182 40 = true := by decide +kernel
private lemma hOrig_16_p2 : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap nodeU nodeFb capSep2 nodeGuards nodeChildEdges node_varOf clauseDB 13222 40 = true := by decide +kernel
private lemma hOrig_16_p3 : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap nodeU nodeFb capSep2 nodeGuards nodeChildEdges node_varOf clauseDB 13262 40 = true := by decide +kernel
private lemma hOrig_16_p4 : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap nodeU nodeFb capSep2 nodeGuards nodeChildEdges node_varOf clauseDB 13302 40 = true := by decide +kernel
private lemma hOrig_16_p5 : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap nodeU nodeFb capSep2 nodeGuards nodeChildEdges node_varOf clauseDB 13342 40 = true := by decide +kernel
private lemma hOrig_16_p6 : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap nodeU nodeFb capSep2 nodeGuards nodeChildEdges node_varOf clauseDB 13382 40 = true := by decide +kernel
private lemma hOrig_16_p7 : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap nodeU nodeFb capSep2 nodeGuards nodeChildEdges node_varOf clauseDB 13422 40 = true := by decide +kernel
private lemma hOrig_16_p8 : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap nodeU nodeFb capSep2 nodeGuards nodeChildEdges node_varOf clauseDB 13462 40 = true := by decide +kernel
private lemma hOrig_16_p9 : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap nodeU nodeFb capSep2 nodeGuards nodeChildEdges node_varOf clauseDB 13502 40 = true := by decide +kernel

theorem hOrig_16 : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap nodeU nodeFb capSep2 nodeGuards nodeChildEdges node_varOf clauseDB 13142 400 = true := checkSubOrigRange_append 360 40 13142 (checkSubOrigRange_append 320 40 13142 (checkSubOrigRange_append 280 40 13142 (checkSubOrigRange_append 240 40 13142 (checkSubOrigRange_append 200 40 13142 (checkSubOrigRange_append 160 40 13142 (checkSubOrigRange_append 120 40 13142 (checkSubOrigRange_append 80 40 13142 (checkSubOrigRange_append 40 40 13142 (hOrig_16_p0) hOrig_16_p1) hOrig_16_p2) hOrig_16_p3) hOrig_16_p4) hOrig_16_p5) hOrig_16_p6) hOrig_16_p7) hOrig_16_p8) hOrig_16_p9

end Durer.Champions.Tet2116LowAngle.L3_sector_5

end
