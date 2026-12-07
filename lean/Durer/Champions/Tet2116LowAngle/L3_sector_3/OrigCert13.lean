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

private lemma hOrig_13_p0 : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap nodeU nodeFb capSep2 nodeGuards nodeChildEdges node_varOf clauseDB 13865 40 = true := by decide +kernel
private lemma hOrig_13_p1 : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap nodeU nodeFb capSep2 nodeGuards nodeChildEdges node_varOf clauseDB 13905 40 = true := by decide +kernel
private lemma hOrig_13_p2 : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap nodeU nodeFb capSep2 nodeGuards nodeChildEdges node_varOf clauseDB 13945 40 = true := by decide +kernel
private lemma hOrig_13_p3 : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap nodeU nodeFb capSep2 nodeGuards nodeChildEdges node_varOf clauseDB 13985 40 = true := by decide +kernel
private lemma hOrig_13_p4 : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap nodeU nodeFb capSep2 nodeGuards nodeChildEdges node_varOf clauseDB 14025 40 = true := by decide +kernel
private lemma hOrig_13_p5 : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap nodeU nodeFb capSep2 nodeGuards nodeChildEdges node_varOf clauseDB 14065 40 = true := by decide +kernel
private lemma hOrig_13_p6 : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap nodeU nodeFb capSep2 nodeGuards nodeChildEdges node_varOf clauseDB 14105 40 = true := by decide +kernel
private lemma hOrig_13_p7 : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap nodeU nodeFb capSep2 nodeGuards nodeChildEdges node_varOf clauseDB 14145 40 = true := by decide +kernel
private lemma hOrig_13_p8 : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap nodeU nodeFb capSep2 nodeGuards nodeChildEdges node_varOf clauseDB 14185 40 = true := by decide +kernel
private lemma hOrig_13_p9 : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap nodeU nodeFb capSep2 nodeGuards nodeChildEdges node_varOf clauseDB 14225 40 = true := by decide +kernel

theorem hOrig_13 : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap nodeU nodeFb capSep2 nodeGuards nodeChildEdges node_varOf clauseDB 13865 400 = true := checkSubOrigRange_append 360 40 13865 (checkSubOrigRange_append 320 40 13865 (checkSubOrigRange_append 280 40 13865 (checkSubOrigRange_append 240 40 13865 (checkSubOrigRange_append 200 40 13865 (checkSubOrigRange_append 160 40 13865 (checkSubOrigRange_append 120 40 13865 (checkSubOrigRange_append 80 40 13865 (checkSubOrigRange_append 40 40 13865 (hOrig_13_p0) hOrig_13_p1) hOrig_13_p2) hOrig_13_p3) hOrig_13_p4) hOrig_13_p5) hOrig_13_p6) hOrig_13_p7) hOrig_13_p8) hOrig_13_p9

end Durer.Champions.Tet2116LowAngle.L3_sector_3

end
