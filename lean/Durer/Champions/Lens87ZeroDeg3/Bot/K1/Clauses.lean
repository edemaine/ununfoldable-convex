module

public import Durer.Lrat
public import Durer.Champions.Lens87ZeroDeg3.Bot.K1.Clauses0
public import Durer.Champions.Lens87ZeroDeg3.Bot.K1.Clauses1

public section

namespace Durer.Champions.Lens87ZeroDeg3.Bot.K1

open Durer.Cert

@[expose] def nOrig : Nat := 2758
@[expose] def nTotal : Nat := 12423

@[expose] def clauseTree : CTree := (CTree.split 12000 clauseTree_0 clauseTree_1)

@[expose] noncomputable def clauseDB : Nat → Nat := clauseTree.get

theorem hEmptyClause : clauseOf clauseDB (nTotal - 1) = [] := by decide +kernel

end Durer.Champions.Lens87ZeroDeg3.Bot.K1

end
