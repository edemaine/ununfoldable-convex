module

public import Durer.Lrat
public import Durer.Champions.Tet2116LowAngle.L4_global.Clauses0

public section

namespace Durer.Champions.Tet2116LowAngle.L4_global

open Durer.Cert

@[expose] def nOrig : Nat := 1342
@[expose] def nTotal : Nat := 1476

@[expose] def clauseTree : CTree := ctreePart_0

@[expose] noncomputable def clauseDB (i : Nat) : Nat := clauseTree.get i

theorem hEmptyClause : clauseOf clauseDB (nTotal - 1) = [] := by decide +kernel

end Durer.Champions.Tet2116LowAngle.L4_global

end
