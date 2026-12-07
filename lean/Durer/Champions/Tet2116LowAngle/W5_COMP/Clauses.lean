module

public import Durer.Lrat
public import Durer.Champions.Tet2116LowAngle.W5_COMP.Clauses0

public section

namespace Durer.Champions.Tet2116LowAngle.W5_COMP

open Durer.Cert

@[expose] def nOrig : Nat := 2284
@[expose] def nTotal : Nat := 5059

@[expose] def clauseTree : CTree := ctreePart_0

@[expose] noncomputable def clauseDB (i : Nat) : Nat := clauseTree.get i

theorem hEmptyClause : clauseOf clauseDB (nTotal - 1) = [] := by decide +kernel

end Durer.Champions.Tet2116LowAngle.W5_COMP

end
