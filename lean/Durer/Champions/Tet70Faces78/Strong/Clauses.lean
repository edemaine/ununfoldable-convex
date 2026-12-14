module

public import Durer.Lrat
public import Durer.Champions.Tet70Faces78.Strong.Clauses0

public section

namespace Durer.Champions.Tet70Faces78.Strong

open Durer.Cert

@[expose] def nOrig : Nat := 1974
@[expose] def nTotal : Nat := 6200

@[expose] def clauseTree : CTree := clauseTree_0

@[expose] noncomputable def clauseDB : Nat → Nat := clauseTree.get

theorem hEmptyClause : clauseOf clauseDB (nTotal - 1) = [] := by decide +kernel

end Durer.Champions.Tet70Faces78.Strong

end
