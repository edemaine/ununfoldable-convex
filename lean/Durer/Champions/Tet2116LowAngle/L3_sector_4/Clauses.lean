module

public import Durer.Lrat
public import Durer.Champions.Tet2116LowAngle.L3_sector_4.Clauses0
public import Durer.Champions.Tet2116LowAngle.L3_sector_4.Clauses1
public import Durer.Champions.Tet2116LowAngle.L3_sector_4.Clauses2
public import Durer.Champions.Tet2116LowAngle.L3_sector_4.Clauses3

public section

namespace Durer.Champions.Tet2116LowAngle.L3_sector_4

open Durer.Cert

@[expose] def nOrig : Nat := 12879
@[expose] def nTotal : Nat := 36251

@[expose] def clauseTree : CTree := (CTree.split 20000 (CTree.split 10000 ctreePart_0 ctreePart_1) (CTree.split 30000 ctreePart_2 ctreePart_3))

@[expose] noncomputable def clauseDB (i : Nat) : Nat := clauseTree.get i

theorem hEmptyClause : clauseOf clauseDB (nTotal - 1) = [] := by decide +kernel

end Durer.Champions.Tet2116LowAngle.L3_sector_4

end
