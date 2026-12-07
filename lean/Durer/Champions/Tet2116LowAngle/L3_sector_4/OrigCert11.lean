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

private lemma hOrig_11_p0 : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap nodeU nodeFb capSep2 nodeGuards nodeChildEdges node_varOf clauseDB 10781 40 = true := by decide +kernel
private lemma hOrig_11_p1 : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap nodeU nodeFb capSep2 nodeGuards nodeChildEdges node_varOf clauseDB 10821 40 = true := by decide +kernel
private lemma hOrig_11_p2 : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap nodeU nodeFb capSep2 nodeGuards nodeChildEdges node_varOf clauseDB 10861 40 = true := by decide +kernel
private lemma hOrig_11_p3 : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap nodeU nodeFb capSep2 nodeGuards nodeChildEdges node_varOf clauseDB 10901 40 = true := by decide +kernel
private lemma hOrig_11_p4 : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap nodeU nodeFb capSep2 nodeGuards nodeChildEdges node_varOf clauseDB 10941 40 = true := by decide +kernel
private lemma hOrig_11_p5 : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap nodeU nodeFb capSep2 nodeGuards nodeChildEdges node_varOf clauseDB 10981 40 = true := by decide +kernel
private lemma hOrig_11_p6 : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap nodeU nodeFb capSep2 nodeGuards nodeChildEdges node_varOf clauseDB 11021 40 = true := by decide +kernel
private lemma hOrig_11_p7 : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap nodeU nodeFb capSep2 nodeGuards nodeChildEdges node_varOf clauseDB 11061 40 = true := by decide +kernel
private lemma hOrig_11_p8 : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap nodeU nodeFb capSep2 nodeGuards nodeChildEdges node_varOf clauseDB 11101 40 = true := by decide +kernel
private lemma hOrig_11_p9 : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap nodeU nodeFb capSep2 nodeGuards nodeChildEdges node_varOf clauseDB 11141 40 = true := by decide +kernel

theorem hOrig_11 : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap nodeU nodeFb capSep2 nodeGuards nodeChildEdges node_varOf clauseDB 10781 400 = true := checkSubOrigRange_append 360 40 10781 (checkSubOrigRange_append 320 40 10781 (checkSubOrigRange_append 280 40 10781 (checkSubOrigRange_append 240 40 10781 (checkSubOrigRange_append 200 40 10781 (checkSubOrigRange_append 160 40 10781 (checkSubOrigRange_append 120 40 10781 (checkSubOrigRange_append 80 40 10781 (checkSubOrigRange_append 40 40 10781 (hOrig_11_p0) hOrig_11_p1) hOrig_11_p2) hOrig_11_p3) hOrig_11_p4) hOrig_11_p5) hOrig_11_p6) hOrig_11_p7) hOrig_11_p8) hOrig_11_p9

end Durer.Champions.Tet2116LowAngle.L3_sector_4

end
