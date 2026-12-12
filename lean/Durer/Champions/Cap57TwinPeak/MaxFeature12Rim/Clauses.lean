module

public import Durer.Lrat
public import Durer.Champions.Cap57TwinPeak.MaxFeature12Rim.Clauses0
public import Durer.Champions.Cap57TwinPeak.MaxFeature12Rim.Clauses1

public section

namespace Durer.Champions.Cap57TwinPeak.MaxFeature12Rim

open Durer.Cert

@[expose] def nOrig : Nat := 6015
@[expose] def nTotal : Nat := 15098

@[expose] def clauseTree : CTree := (CTree.split 12000 clauseTree_0 clauseTree_1)

@[expose] noncomputable def clauseDB : Nat → Nat := clauseTree.get

theorem hEmptyClause : clauseOf clauseDB (nTotal - 1) = [] := by decide +kernel

end Durer.Champions.Cap57TwinPeak.MaxFeature12Rim

end
