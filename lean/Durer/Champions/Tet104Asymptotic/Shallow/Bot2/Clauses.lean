module

public import Durer.Lrat
public import Durer.Champions.Tet104Asymptotic.Shallow.Bot2.Clauses0

public section

namespace Durer.Champions.Tet104Asymptotic.Shallow.Bot2

open Durer.Cert

@[expose] def nOrig : Nat := 2594
@[expose] def nTotal : Nat := 8303

@[expose] def clauseTree : CTree := clauseTree_0

@[expose] noncomputable def clauseDB : Nat → Nat := clauseTree.get

theorem hEmptyClause : clauseOf clauseDB (nTotal - 1) = [] := by decide +kernel

end Durer.Champions.Tet104Asymptotic.Shallow.Bot2

end
