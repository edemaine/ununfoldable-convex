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

private lemma hOrig_19_p0 : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap nodeU nodeFb capSep2 nodeGuards nodeChildEdges node_varOf clauseDB 16265 40 = true := by decide +kernel
private lemma hOrig_19_p1 : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap nodeU nodeFb capSep2 nodeGuards nodeChildEdges node_varOf clauseDB 16305 40 = true := by decide +kernel
private lemma hOrig_19_p2 : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap nodeU nodeFb capSep2 nodeGuards nodeChildEdges node_varOf clauseDB 16345 40 = true := by decide +kernel
private lemma hOrig_19_p3 : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap nodeU nodeFb capSep2 nodeGuards nodeChildEdges node_varOf clauseDB 16385 40 = true := by decide +kernel
private lemma hOrig_19_p4 : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap nodeU nodeFb capSep2 nodeGuards nodeChildEdges node_varOf clauseDB 16425 16 = true := by decide +kernel

theorem hOrig_19 : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap nodeU nodeFb capSep2 nodeGuards nodeChildEdges node_varOf clauseDB 16265 176 = true := checkSubOrigRange_append 160 16 16265 (checkSubOrigRange_append 120 40 16265 (checkSubOrigRange_append 80 40 16265 (checkSubOrigRange_append 40 40 16265 (hOrig_19_p0) hOrig_19_p1) hOrig_19_p2) hOrig_19_p3) hOrig_19_p4

end Durer.Champions.Tet2116LowAngle.L3_sector_3

end
