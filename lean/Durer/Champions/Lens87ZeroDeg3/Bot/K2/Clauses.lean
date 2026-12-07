module

public import Durer.Lrat
public import Durer.Champions.Lens87ZeroDeg3.Bot.K2.Clauses0

public section

namespace Durer.Champions.Lens87ZeroDeg3.Bot.K2

open Durer.Cert

@[expose] def nOrig : Nat := 2773
@[expose] def nTotal : Nat := 10217

@[expose] def clauseTree : CTree := clauseTree_0

@[expose] noncomputable def clauseDB : Nat → Nat := clauseTree.get

theorem hEmptyClause : clauseOf clauseDB (nTotal - 1) = [] := by decide +kernel

end Durer.Champions.Lens87ZeroDeg3.Bot.K2

end
