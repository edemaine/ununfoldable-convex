module

public import Durer.AsymptoticCapBridge.HierLrat
public import Durer.Champions.Tet2116LowAngle.BaseData
public import Durer.Champions.Tet2116LowAngle.EdgeDefs
public import Durer.Champions.Tet2116LowAngle.W2_COMP.Meta
public import Durer.Champions.Tet2116LowAngle.W2_COMP.Clauses

public section

namespace Durer.Champions.Tet2116LowAngle.W2_COMP

open Durer Durer.Cert Durer.AsymptoticCapBridge Durer.Champions.Tet2116LowAngle

set_option maxRecDepth 4000

private lemma hOrig_1_p0 : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap nodeU nodeFb capSep2 nodeGuards nodeChildEdges node_varOf clauseDB 1800 150 = true := by decide +kernel
private lemma hOrig_1_p1 : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap nodeU nodeFb capSep2 nodeGuards nodeChildEdges node_varOf clauseDB 1950 150 = true := by decide +kernel
private lemma hOrig_1_p2 : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap nodeU nodeFb capSep2 nodeGuards nodeChildEdges node_varOf clauseDB 2100 150 = true := by decide +kernel
private lemma hOrig_1_p3 : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap nodeU nodeFb capSep2 nodeGuards nodeChildEdges node_varOf clauseDB 2250 34 = true := by decide +kernel

theorem hOrig_1 : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap nodeU nodeFb capSep2 nodeGuards nodeChildEdges node_varOf clauseDB 1800 484 = true := checkSubOrigRange_append 450 34 1800 (checkSubOrigRange_append 300 150 1800 (checkSubOrigRange_append 150 150 1800 (hOrig_1_p0) hOrig_1_p1) hOrig_1_p2) hOrig_1_p3

end Durer.Champions.Tet2116LowAngle.W2_COMP

end
