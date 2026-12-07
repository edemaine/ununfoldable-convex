module

public import Durer.Lrat
public import Durer.Champions.Tet2116LowAngle.L3_sector_3.Clauses0
public import Durer.Champions.Tet2116LowAngle.L3_sector_3.Clauses1
public import Durer.Champions.Tet2116LowAngle.L3_sector_3.Clauses2
public import Durer.Champions.Tet2116LowAngle.L3_sector_3.Clauses3
public import Durer.Champions.Tet2116LowAngle.L3_sector_3.Clauses4

public section

namespace Durer.Champions.Tet2116LowAngle.L3_sector_3

open Durer.Cert

@[expose] def nOrig : Nat := 16441
@[expose] def nTotal : Nat := 49880

@[expose] def clauseTree : CTree := (CTree.split 20000 (CTree.split 10000 ctreePart_0 ctreePart_1) (CTree.split 30000 ctreePart_2 (CTree.split 40000 ctreePart_3 ctreePart_4)))

@[expose] noncomputable def clauseDB (i : Nat) : Nat := clauseTree.get i

theorem hEmptyClause : clauseOf clauseDB (nTotal - 1) = [] := by decide +kernel

end Durer.Champions.Tet2116LowAngle.L3_sector_3

end
