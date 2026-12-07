module

public import Durer.Lrat
public import Durer.Champions.Tet104Asymptotic.Shallow.Bot0.Clauses0

public section

namespace Durer.Champions.Tet104Asymptotic.Shallow.Bot0

open Durer.Cert

@[expose] def nOrig : Nat := 4066
@[expose] def nTotal : Nat := 11304

@[expose] def clauseTree : CTree := clauseTree_0

@[expose] noncomputable def clauseDB : Nat → Nat := clauseTree.get

theorem hEmptyClause : clauseOf clauseDB (nTotal - 1) = [] := by decide +kernel

end Durer.Champions.Tet104Asymptotic.Shallow.Bot0

end
