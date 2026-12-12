module

public import Durer.Lrat
public import Durer.Champions.Cap57TwinPeak.FlatRim3Rim.Clauses0
public import Durer.Champions.Cap57TwinPeak.FlatRim3Rim.Clauses1
public import Durer.Champions.Cap57TwinPeak.FlatRim3Rim.Clauses2
public import Durer.Champions.Cap57TwinPeak.FlatRim3Rim.Clauses3

public section

namespace Durer.Champions.Cap57TwinPeak.FlatRim3Rim

open Durer.Cert

@[expose] def nOrig : Nat := 14089
@[expose] def nTotal : Nat := 45474

@[expose] def clauseTree : CTree := (CTree.split 24000 (CTree.split 12000 clauseTree_0 clauseTree_1) (CTree.split 36000 clauseTree_2 clauseTree_3))

@[expose] noncomputable def clauseDB : Nat → Nat := clauseTree.get

theorem hEmptyClause : clauseOf clauseDB (nTotal - 1) = [] := by decide +kernel

end Durer.Champions.Cap57TwinPeak.FlatRim3Rim

end
