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

private lemma hOrig_4_p0 : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap nodeU nodeFb capSep2 nodeGuards nodeChildEdges node_varOf clauseDB 4800 150 = true := by decide +kernel
private lemma hOrig_4_p1 : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap nodeU nodeFb capSep2 nodeGuards nodeChildEdges node_varOf clauseDB 4950 150 = true := by decide +kernel
private lemma hOrig_4_p2 : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap nodeU nodeFb capSep2 nodeGuards nodeChildEdges node_varOf clauseDB 5100 150 = true := by decide +kernel
private lemma hOrig_4_p3 : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap nodeU nodeFb capSep2 nodeGuards nodeChildEdges node_varOf clauseDB 5250 150 = true := by decide +kernel
private lemma hOrig_4_p4 : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap nodeU nodeFb capSep2 nodeGuards nodeChildEdges node_varOf clauseDB 5400 150 = true := by decide +kernel
private lemma hOrig_4_p5 : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap nodeU nodeFb capSep2 nodeGuards nodeChildEdges node_varOf clauseDB 5550 150 = true := by decide +kernel
private lemma hOrig_4_p6 : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap nodeU nodeFb capSep2 nodeGuards nodeChildEdges node_varOf clauseDB 5700 150 = true := by decide +kernel
private lemma hOrig_4_p7 : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap nodeU nodeFb capSep2 nodeGuards nodeChildEdges node_varOf clauseDB 5850 150 = true := by decide +kernel

theorem hOrig_4 : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap nodeU nodeFb capSep2 nodeGuards nodeChildEdges node_varOf clauseDB 4800 1200 = true := checkSubOrigRange_append 1050 150 4800 (checkSubOrigRange_append 900 150 4800 (checkSubOrigRange_append 750 150 4800 (checkSubOrigRange_append 600 150 4800 (checkSubOrigRange_append 450 150 4800 (checkSubOrigRange_append 300 150 4800 (checkSubOrigRange_append 150 150 4800 (hOrig_4_p0) hOrig_4_p1) hOrig_4_p2) hOrig_4_p3) hOrig_4_p4) hOrig_4_p5) hOrig_4_p6) hOrig_4_p7

end Durer.Champions.Tet2116LowAngle.L3_sector_4

end
