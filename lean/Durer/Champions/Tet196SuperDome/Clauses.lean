module

public import Durer.Lrat
public import Durer.Champions.Tet196SuperDome.Clauses0
public import Durer.Champions.Tet196SuperDome.Clauses1
public import Durer.Champions.Tet196SuperDome.Clauses2
public import Durer.Champions.Tet196SuperDome.Clauses3

public section

namespace Durer.Champions.Tet196SuperDome

open Durer.Cert

@[expose] def nStruct : Nat := 10883
@[expose] def nEdgeFast : Nat := 862
@[expose] def nEdgeExact : Nat := 6
@[expose] def nExtEdge : Nat := 323
@[expose] def nOrig : Nat := 12074
@[expose] def nTotal : Nat := 56732

@[expose] def clauseTree : CTree := (CTree.split 28384 (CTree.split 14192 clauseTree_0 clauseTree_1) (CTree.split 42576 clauseTree_2 clauseTree_3))

@[expose] noncomputable def clauseDB : Nat → Nat := clauseTree.get

theorem hEmptyClause : clauseOf clauseDB (nTotal - 1) = [] := by decide +kernel

end Durer.Champions.Tet196SuperDome

end
