module

public import Durer.Lrat
public import Durer.Champions.Tet104Asymptotic.Shallow.Top.Clauses0

public section

namespace Durer.Champions.Tet104Asymptotic.Shallow.Top

open Durer.Cert

@[expose] def nOrig : Nat := 4196
@[expose] def nTotal : Nat := 11762

@[expose] def clauseTree : CTree := clauseTree_0

@[expose] noncomputable def clauseDB : Nat → Nat := clauseTree.get

theorem hEmptyClause : clauseOf clauseDB (nTotal - 1) = [] := by decide +kernel

end Durer.Champions.Tet104Asymptotic.Shallow.Top

end
