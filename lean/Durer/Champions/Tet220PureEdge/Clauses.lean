module

public import Durer.Lrat
public import Durer.Champions.Tet220PureEdge.Clauses0
public import Durer.Champions.Tet220PureEdge.Clauses1
public import Durer.Champions.Tet220PureEdge.Clauses2
public import Durer.Champions.Tet220PureEdge.Clauses3

public section

namespace Durer.Champions.Tet220PureEdge

open Durer.Cert

@[expose] def nStruct : Nat := 11479
@[expose] def nEdgeCl : Nat := 1113
@[expose] def nOrig : Nat := 12592
@[expose] def nTotal : Nat := 48851

@[expose] def clauseTree : CTree := (CTree.split 24448 (CTree.split 12224 clauseTree_0 clauseTree_1) (CTree.split 36672 clauseTree_2 clauseTree_3))

@[expose] noncomputable def clauseDB : Nat → Nat := clauseTree.get

theorem hEmptyClause : clauseOf clauseDB (nTotal - 1) = [] := by decide +kernel

end Durer.Champions.Tet220PureEdge

end
