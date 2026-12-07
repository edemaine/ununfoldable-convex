module

public import Durer.Lrat
public import Durer.Champions.Cap57Spread.Equil3Rim.Clauses0
public import Durer.Champions.Cap57Spread.Equil3Rim.Clauses1
public import Durer.Champions.Cap57Spread.Equil3Rim.Clauses2

public section

namespace Durer.Champions.Cap57Spread.Equil3Rim

open Durer.Cert

@[expose] def nOrig : Nat := 11046
@[expose] def nTotal : Nat := 28774

@[expose] def clauseTree : CTree := (CTree.split 12000 clauseTree_0 (CTree.split 24000 clauseTree_1 clauseTree_2))

@[expose] noncomputable def clauseDB : Nat → Nat := clauseTree.get

theorem hEmptyClause : clauseOf clauseDB (nTotal - 1) = [] := by decide +kernel

end Durer.Champions.Cap57Spread.Equil3Rim

end
