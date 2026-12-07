module

public import Durer.Lrat
public import Durer.Champions.Lens87ZeroDeg3.Top.Clauses0
public import Durer.Champions.Lens87ZeroDeg3.Top.Clauses1

public section

namespace Durer.Champions.Lens87ZeroDeg3.Top

open Durer.Cert

@[expose] def nOrig : Nat := 3200
@[expose] def nTotal : Nat := 13550

@[expose] def clauseTree : CTree := (CTree.split 12000 clauseTree_0 clauseTree_1)

@[expose] noncomputable def clauseDB : Nat → Nat := clauseTree.get

theorem hEmptyClause : clauseOf clauseDB (nTotal - 1) = [] := by decide +kernel

end Durer.Champions.Lens87ZeroDeg3.Top

end
