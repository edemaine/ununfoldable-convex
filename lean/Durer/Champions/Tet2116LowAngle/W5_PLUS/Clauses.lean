module

public import Durer.Lrat
public import Durer.Champions.Tet2116LowAngle.W5_PLUS.Clauses0

public section

namespace Durer.Champions.Tet2116LowAngle.W5_PLUS

open Durer.Cert

@[expose] def nOrig : Nat := 3004
@[expose] def nTotal : Nat := 6527

@[expose] def clauseTree : CTree := ctreePart_0

@[expose] noncomputable def clauseDB (i : Nat) : Nat := clauseTree.get i

theorem hEmptyClause : clauseOf clauseDB (nTotal - 1) = [] := by decide +kernel

end Durer.Champions.Tet2116LowAngle.W5_PLUS

end
