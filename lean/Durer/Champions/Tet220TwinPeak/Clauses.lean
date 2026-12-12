module

public import Durer.Lrat
public import Durer.Champions.Tet220TwinPeak.Clauses0
public import Durer.Champions.Tet220TwinPeak.Clauses1
public import Durer.Champions.Tet220TwinPeak.Clauses2
public import Durer.Champions.Tet220TwinPeak.Clauses3

public section

namespace Durer.Champions.Tet220TwinPeak

open Durer.Cert

@[expose] def nStruct : Nat := 9559
@[expose] def nEdgeCl : Nat := 893
@[expose] def nOrig : Nat := 10452
@[expose] def nTotal : Nat := 54170

@[expose] def clauseTree : CTree := (CTree.split 27104 (CTree.split 13552 clauseTree_0 clauseTree_1) (CTree.split 40656 clauseTree_2 clauseTree_3))

@[expose] noncomputable def clauseDB : Nat → Nat := clauseTree.get

theorem hEmptyClause : clauseOf clauseDB (nTotal - 1) = [] := by decide +kernel

end Durer.Champions.Tet220TwinPeak

end
