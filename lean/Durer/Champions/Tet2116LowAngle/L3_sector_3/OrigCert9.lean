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

private lemma hOrig_9_p0 : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap nodeU nodeFb capSep2 nodeGuards nodeChildEdges node_varOf clauseDB 10800 150 = true := by decide +kernel
private lemma hOrig_9_p1 : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap nodeU nodeFb capSep2 nodeGuards nodeChildEdges node_varOf clauseDB 10950 150 = true := by decide +kernel
private lemma hOrig_9_p2 : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap nodeU nodeFb capSep2 nodeGuards nodeChildEdges node_varOf clauseDB 11100 150 = true := by decide +kernel
private lemma hOrig_9_p3 : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap nodeU nodeFb capSep2 nodeGuards nodeChildEdges node_varOf clauseDB 11250 150 = true := by decide +kernel
private lemma hOrig_9_p4 : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap nodeU nodeFb capSep2 nodeGuards nodeChildEdges node_varOf clauseDB 11400 150 = true := by decide +kernel
private lemma hOrig_9_p5 : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap nodeU nodeFb capSep2 nodeGuards nodeChildEdges node_varOf clauseDB 11550 150 = true := by decide +kernel
private lemma hOrig_9_p6 : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap nodeU nodeFb capSep2 nodeGuards nodeChildEdges node_varOf clauseDB 11700 150 = true := by decide +kernel
private lemma hOrig_9_p7 : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap nodeU nodeFb capSep2 nodeGuards nodeChildEdges node_varOf clauseDB 11850 150 = true := by decide +kernel

theorem hOrig_9 : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap nodeU nodeFb capSep2 nodeGuards nodeChildEdges node_varOf clauseDB 10800 1200 = true := checkSubOrigRange_append 1050 150 10800 (checkSubOrigRange_append 900 150 10800 (checkSubOrigRange_append 750 150 10800 (checkSubOrigRange_append 600 150 10800 (checkSubOrigRange_append 450 150 10800 (checkSubOrigRange_append 300 150 10800 (checkSubOrigRange_append 150 150 10800 (hOrig_9_p0) hOrig_9_p1) hOrig_9_p2) hOrig_9_p3) hOrig_9_p4) hOrig_9_p5) hOrig_9_p6) hOrig_9_p7

end Durer.Champions.Tet2116LowAngle.L3_sector_3

end
